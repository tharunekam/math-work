#!/usr/bin/env python3
"""Focused tests of source binding, audit-report parsing, and process-group timeout."""
import json
from pathlib import Path
import sys
import tempfile
import unittest
import verify


def message(data, line, severity="information", filename="<stdin>"):
    return json.dumps({
        "data": data, "severity": severity, "fileName": filename,
        "pos": {"line": line, "column": 0},
    })


class AuditTests(unittest.TestCase):
    def setUp(self):
        self.name = "Research.example"
        self.payload, self.nonce, self.line, self.lines = verify.audit_payload(
            "theorem Research.example : True := True.intro\n", [self.name]
        )

    def log(self, report):
        return "\n".join([
            message(self.nonce, self.line),
            message(report, self.lines[self.name]),
        ])

    def test_standard_axioms_and_empty_axioms_pass(self):
        for report in [
            "'Research.example' does not depend on any axioms",
            "'Research.example' depends on axioms: [propext,\n Classical.choice, Quot.sound]",
        ]:
            self.assertTrue(verify.audit_stdout(
                self.log(report), self.nonce, self.line, self.lines)["passed"])

    def test_forbidden_axiom_fails(self):
        result = verify.audit_stdout(
            self.log("'Research.example' depends on axioms: [propext, sorryAx]"),
            self.nonce, self.line, self.lines)
        self.assertFalse(result["passed"])

    def test_earlier_or_wrong_position_report_cannot_substitute(self):
        text = "\n".join([
            message("'Research.example' depends on axioms: [propext]", 1),
            message(self.nonce, self.line),
            message("'Research.example' depends on axioms: [propext]", self.lines[self.name] + 1),
        ])
        self.assertFalse(verify.audit_stdout(text, self.nonce, self.line, self.lines)["passed"])

    def test_compiler_error_fails_even_with_good_report(self):
        text = self.log("'Research.example' does not depend on any axioms")
        text += "\n" + message("an error", 1, "error")
        self.assertFalse(verify.audit_stdout(text, self.nonce, self.line, self.lines)["passed"])

    def test_duplicate_marker_fails(self):
        text = self.log("'Research.example' does not depend on any axioms")
        text += "\n" + message(self.nonce, self.line)
        self.assertFalse(verify.audit_stdout(text, self.nonce, self.line, self.lines)["passed"])

    def test_nested_comments_and_strings_are_ignored(self):
        source = '/- sorry /- axiom -/ admit -/\n#print "native_decide"\ntheorem fine : True := by sorry'
        clean = verify.stripped_lean(source)
        self.assertEqual(verify.re.findall(r"\b(?:sorry|admit|axiom|native_decide)\b", clean), ["sorry"])

    def test_timeout_records_complete_diagnostics(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            recorder = verify.Recorder(root)
            receipt = recorder.run(
                "timeout", [sys.executable, "-c",
                    "import sys,time; print('started',flush=True); print('diagnostic',file=sys.stderr,flush=True); time.sleep(30)"],
                root, {}, timeout=1,
            )
            self.assertEqual(receipt["exit_code"], 124)
            self.assertTrue(receipt["timed_out"])
            self.assertIn("started", recorder.stdout(receipt))
            self.assertIn("diagnostic", (root / receipt["stderr_path"]).read_text())


if __name__ == "__main__":
    unittest.main()

