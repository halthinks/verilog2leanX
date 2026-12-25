"""Security regression tests for frontend.py and sat_compare.py hardening."""
from pathlib import Path
import tempfile
import unittest

from verilog2lean.expr import Unsupported
from verilog2lean.frontend import audit_source, elaborate, validate_rtl_path
from properties.sat_compare import sat


class SecurityHardeningTests(unittest.TestCase):
    def test_validate_rtl_path_blocks_traversal_injection_and_symlink(self):
        for bad in (
            "a.sv; exec -- id",
            "../secret.sv",
            "sub/../secret.sv",
            "-f.sv",
            "*.sv",
            "a b.sv",
            "bad\nfile.sv",
        ):
            with self.subTest(path=bad), self.assertRaises(Unsupported):
                validate_rtl_path(bad)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "ws"
            root.mkdir()
            outside = Path(tmp) / "secret.sv"
            outside.write_text("module s; endmodule\n")
            with self.assertRaises(Unsupported):
                validate_rtl_path(outside, allowed_root=root)
            link = root / "link.sv"
            link.symlink_to(outside)
            with self.assertRaises(Unsupported):
                validate_rtl_path(link, allowed_root=root)
            ok_file = root / "ok.sv"
            ok_file.write_text("module ok; endmodule\n")
            self.assertEqual(validate_rtl_path(ok_file, allowed_root=root), ok_file)

    def test_audit_source_blocks_line_splices_and_host_io_tasks(self):
        for snippet in (
            b'`in\\\nclude "secret.vh"\n',
            b'initial $read\\\nmemh("secret.hex", mem);\n',
            b'initial $system("id");\n',
            b'initial $popen("id", "r");\n',
            b'initial $fopen("/tmp/x", "w");\n',
            b'initial $writememh("/tmp/x", mem);\n',
            b'initial $writememb("/tmp/x", mem);\n',
        ):
            with self.subTest(snippet=snippet), self.assertRaises(Unsupported):
                audit_source(b"module d; " + snippet + b"endmodule\n", "dut.sv")

    def test_sat_rejects_yosys_script_injection_before_exec(self):
        for bad in (
            ["a.sv; exec -- touch pwn"],
            ["../a.sv"],
            ["*.sv"],
            ["-p.sv"],
        ):
            with self.subTest(files=bad), self.assertRaises(Unsupported):
                sat(bad, "module v2l_observer; endmodule\n", 0, 5)

    def test_elaborate_rejects_parent_traversal(self):
        with self.assertRaises(Unsupported):
            elaborate(["../secret.sv"], "dut", {}, [])


if __name__ == "__main__":
    unittest.main()
