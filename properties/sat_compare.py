"""Re-elaborate an audited assertion suite and check it via Yosys SAT."""
import argparse
import json
import os
from pathlib import Path
import re
import resource
import subprocess
from tempfile import TemporaryDirectory
import time

from verilog2lean.frontend import elaborate, digest, ident, validate_rtl_path
from verilog2lean.lower import Circuit, Unsupported

from .check import Interface, contract_object, audit, emit
from .english import parse_english


def monitor(top, io, params, props):
    """Generate an independent RTL observer that preserves the original DUT."""
    prefix = "v2l_"
    ports = io.net.module["ports"]
    for name in [top] + list(ports):
        if ident(name).startswith(prefix):
            raise Unsupported("reserved monitor prefix v2l_")
    emitted = [f"input [{len(p['bits'])-1}:0] {k}"
               for k, p in ports.items() if p["direction"] == "input"]
    for k in range(len(props)):
        emitted += [f"output v2l_ok{k}", f"output reg v2l_hit{k}"]
    lines = ["module v2l_observer(" + ", ".join(emitted) + ");"]
    for out, row in io.outputs.items():
        lines.append(f"wire [{row['width']-1}:0] {out};")
    if any(type(v) != int or not 0 <= v < 2**31 for v in params.values()):
        raise Unsupported("SAT observer requires nonnegative 31-bit integer parameters")
    overrides = ", ".join(f".{ident(k)}({v})" for k, v in params.items())
    param_text = f" #({overrides})" if overrides else ""
    wiring = ", ".join(f".{name}({name})" for name in ports)
    lines.append(f"{top}{param_text} v2l_dut({wiring});")

    for k, p in enumerate(props):
        enable = " && ".join(f"({a.name} == {io.signal(a.name)['width']}'d{a.value})"
                             for a in p.trigger) or "1'b1"
        hit = f"v2l_hit{k}"
        width = io.signal(p.output)["width"]
        prev = f"v2l_prev{k}"
        if not p.following or p.mode in ("stable", "past"):
            lines.append(f"reg [{width-1}:0] {prev};")
        if not p.following and p.mode == "current":
            lines.append(f"reg [{width-1}:0] v2l_rhs{k};")
        lines.append(f"always @({io.edge} {io.clock}) begin")
        lines.append(f"  {hit} <= {enable};")
        if p.following:
            # A following-frame test evaluates the output in frame two.
            # The right side may be registered (history) or combinational.
            lhs = p.output
            if p.mode in ("stable", "past"):
                lines.append(f"  {prev} <= {p.rhs};")
                rhs = prev
            else:
                rhs = p.rhs if p.mode == "current" else f"{width}'d{p.rhs}"
        else:
            # Sample an overlapping test entirely in frame one, even if an
            # arbitrary initial state is unreachable after a transition.
            lines.append(f"  {prev} <= {p.output};")
            lhs = prev
            if p.mode == "current":
                rhs = f"v2l_rhs{k}"
                lines.append(f"  {rhs} <= {p.rhs};")
            else:
                rhs = f"{width}'d{p.rhs}"
        lines += ["end", f"assign v2l_ok{k} = !{hit} || ({lhs} == {rhs});"]
    return "\n".join(lines + ["endmodule", ""])


def sat(files, observer, count, timeout):
    tasks = []
    for k in range(count):
        for signal, target in [(f"v2l_ok{k}", 1), (f"v2l_hit{k}", 0)]:
            tasks.append("sat -seq 2 -enable_undef -set-def-inputs -set-init-def -prove-skip 1 "
                         f"-prove {signal} {target}")
    exe = os.environ.get("YOSYS", "yosys")
    safe_files = [str(validate_rtl_path(f).resolve()) for f in files]
    for sf in safe_files:
        validate_rtl_path(sf)
    with TemporaryDirectory(dir=".") as td:
        obs = Path(td) / "observer.sv"
        obs.write_text(observer)
        script = ("read_verilog -sv -noautowire " + " ".join(safe_files)
                  + f" {obs.name}; hierarchy -check -top v2l_observer; proc; flatten; "
                    "memory; opt -full; check -assert; " + "; ".join(tasks))
        p = subprocess.run([exe, "-Q", "-T", "-p", script], cwd=td, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout)
    if p.returncode or re.search(r"^Warning:|from init attribute", p.stdout, re.M):
        lines = [s for s in p.stdout.splitlines() if "Warning:" in s or "ERROR:" in s]
        raise Unsupported("Yosys SAT diagnostic: " + " ".join(lines)[-1200:])
    answers = re.findall(r"^SAT proof finished - (no model found: SUCCESS!|model found: FAIL!)$",
                         p.stdout, re.M)
    if len(answers) != 2*count:
        raise Unsupported("incomplete or unrecognized SAT report")
    results = []
    for k in range(count):
        always = answers[2*k].startswith("no ")
        enabled = answers[2*k+1].startswith("model ")
        results.append(dict(rule=k+1, holds=always, enabled=enabled))
    return results


def compare(directory, timeout=120):
    report = json.loads((directory / "report.json").read_text(), object_pairs_hook=contract_object)
    expected = {"checked": True, "refuted": False}.get(report["status"])
    proof, normalized = (directory/"Check.lean").read_bytes(), (directory/"normalized.sva").read_bytes()
    if (expected is None or report["lean_exit"] != 0 or not report["audit_pass"]
            or not audit((directory/"lean.log").read_text(), report["expected"])["audit_pass"]
            or digest(proof) != report["proof_sha256"] or digest(normalized) != report["normalized_sha256"]):
        raise Unsupported("need an intact checked Lean run or a checked negation")
    start = time.monotonic()
    meta = report["frontend"]
    if meta["defines"] or meta["sv2v"] or meta["defer"]:
        raise Unsupported("only direct elaboration with no preprocessor overrides")
    files = [s["path"] for s in meta["sources"]]
    m, current = elaborate(files, meta["top"], meta["parameters"], [])
    c = Circuit(m).build()
    if c.info["init_attributes"]:
        raise Unsupported("SAT comparison excludes initialized registers")
    if (any(current[key] != meta[key] for key in ("netlist_sha256", "sources", "creator"))
            or digest(c.emit().encode()) != report["model_sha256"]):
        raise Unsupported("design drift")
    io = Interface(c)
    props = io.parse(normalized.decode())
    if "english_sha256" in report:
        rendered = (directory / "normalized.english").read_bytes()
        if digest(rendered) != report["english_sha256"] or parse_english(io, rendered.decode()) != props:
            raise Unsupported("English property drift")
    attempted = None if expected else report["assignment"]
    regenerated, names = emit(io, props, attempted)
    if regenerated.encode() != proof or names != report["expected"]:
        raise Unsupported("property or theorem drift")
    observer = monitor(meta["top"], io, meta["parameters"], props)
    setup = time.monotonic() - start
    results = sat(files, observer, len(props), timeout)
    seconds = time.monotonic()-start
    if not all(r["enabled"] and r["holds"] == expected for r in results):
        raise Unsupported("SAT and Lean disagree or a guard is impossible")
    return dict(top=meta["top"], normalized_sha256=digest(normalized), proof_sha256=digest(proof),
                netlist_sha256=meta["netlist_sha256"], observer_sha256=digest(observer.encode()),
                status=report["status"], results=results, tokens=None, yosys=current["creator"],
                lean_seconds=report["seconds"], lean_peak_child_rss_kib=report["peak_child_rss_kib"],
                sat_seconds=seconds, sat_setup_seconds=setup,
                sat_peak_child_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("directory", type=Path)
    cli.add_argument("--timeout", type=int, default=120)
    args = cli.parse_args()
    try:
        print(json.dumps(compare(args.directory, args.timeout), indent=2))
    except (ValueError, KeyError, OSError, subprocess.SubprocessError) as exc:
        cli.exit(1, f"Comparison failed: {exc}\n")
