"""Regression cases for Lean literals and tracked-source scan boundaries."""

import importlib.util
from pathlib import Path
import re
import subprocess
import tempfile
import unittest


SCRIPT = Path(__file__).with_name("check_lean_sources.py")
spec = importlib.util.spec_from_file_location("check_lean_sources", SCRIPT)
scan = importlib.util.module_from_spec(spec)
spec.loader.exec_module(scan)


class SourceScanTests(unittest.TestCase):
    def forbidden(self, source):
        code = scan.code_only(source)
        self.assertEqual(code.count("\n"), source.count("\n"))
        return re.findall(r"\b(sorry|admit|native_decide|axiom)\b", code)

    def test_characters_do_not_hide_following_code(self):
        for literal in ['\'"\'', r"'\"'", r"'\''", r"'\\'", r"'\x22'", r"'\u0022'", "'λ'"]:
            with self.subTest(literal=literal):
                source = f"def c : Char := {literal}\ntheorem bad : True := by sorry"
                self.assertEqual(self.forbidden(source), ["sorry"])

    def test_raw_strings_mask_only_the_literal(self):
        for hashes in ["", "#", "###"]:
            content = 'sorry admit native_decide axiom\n'
            if hashes:
                content += '"embedded quotes" /- -- ' + '"' + hashes[:-1]
            source = f'def text := r{hashes}"{content}"{hashes}\naxiom bad : False'
            self.assertEqual(self.forbidden(source), ["axiom"])

    def test_comments_strings_and_identifier_primes(self):
        source = r'''/- sorry /- admit -/ native_decide -/
-- axiom
def text := "escaped \" sorry axiom"
def value' := 1
theorem bad : True := by admit
'''
        self.assertEqual(self.forbidden(source), ["admit"])

    def test_tracked_files_exclusions_and_diagnostics(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            subprocess.run(["git", "init", "-q", directory], check=True)
            for name in ["sources/Capture.lean", ".lake/Dependency.lean", "Untracked.lean"]:
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("axiom external : False\n")
            fixture = root / "Fixture.lean"
            fixture.write_text("def ok : True := by trivial\n")
            subprocess.run(["git", "add", "-f", "sources", ".lake", "Fixture.lean"], cwd=root, check=True)
            def run():
                return subprocess.run(["python3", "-I", str(SCRIPT)], cwd=root, capture_output=True, text=True)
            self.assertEqual(run().returncode, 0)
            for token in ["sorry", "admit", "native_decide", "axiom"]:
                fixture.write_text('def c : Char := \'"\'\n' + token + "\n")
                result = run()
                self.assertEqual(result.returncode, 1)
                self.assertIn(f"Fixture.lean:2: forbidden proof token: {token}", result.stdout)


if __name__ == "__main__":
    unittest.main()
