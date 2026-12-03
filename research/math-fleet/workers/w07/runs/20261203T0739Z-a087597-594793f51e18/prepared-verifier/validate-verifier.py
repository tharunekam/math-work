import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
import yaml

base = Path(__file__).parent
packet_root = base / "w07-packet"
driver = packet_root / "research/math-fleet/workers/w07/verification/verify.py"
workflow = packet_root / ".github/workflows/w07-official-check.yml"
spec = importlib.util.spec_from_file_location("checker", driver)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)


class Checks(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.directory = Path(temp.name)
        data = b"static fixture only"
        (self.directory / "candidate.lean").write_bytes(data)
        self.lint = {"type": "step", "theorem": "OMA.solution", "problem": "example.R1.H1",
                     "file": "proofs/example.R1.H1.lean", "imports": "OMAReductions.R_example_R1",
                     "target": "OMA.R_example_R1.H1", "prerequisite": "reductions/example.R1.lean"}
        self.request = {"schema_version": 1, "target_id": self.lint["problem"], "checker_commit": "b" * 40,
                        "proof_sha256": hashlib.sha256(data).hexdigest(), "expected_lint": self.lint,
                        "canonical_inputs": {self.lint["prerequisite"]: "a" * 64}}
        self.verdict = dict(self.lint, ok=True, errors=[], verdict="accepted",
                            reason="kernel accepted; axioms within propext, Classical.choice, Quot.sound",
                            log="OMA_AUDIT_" + "5"*32 + "\n'OMA.solution' depends on axioms: [propext]")

    def validate(self):
        (self.directory / "request.json").write_text(json.dumps(self.request))
        return module.validate_request(self.directory)

    def test_valid(self):
        self.assertEqual(self.validate(), self.request)

    def test_wrong_proof(self):
        self.request["proof_sha256"] = "4" * 64
        with self.assertRaisesRegex(ValueError, "mismatch"):
            self.validate()

    def test_wrong_source(self):
        self.request["checker_commit"] = "main"
        with self.assertRaises(ValueError):
            self.validate()

    def test_missing_parent(self):
        self.request["canonical_inputs"] = {}
        with self.assertRaisesRegex(ValueError, "prerequisite"):
            self.validate()

    def test_invalid_paths(self):
        self.request["canonical_inputs"]["../invalid"] = "a" * 64
        with self.assertRaisesRegex(ValueError, "invalid"):
            self.validate()

    def test_nonproof(self):
        self.lint["type"] = "statement"
        with self.assertRaises(ValueError):
            self.validate()

    def test_changed_identity(self):
        self.lint["problem"] = "second"
        with self.assertRaises(ValueError):
            self.validate()

    def test_axiom_report(self):
        self.assertEqual(module.accepted_axioms(self.verdict, self.lint, 0), ["propext"])

    def test_forbidden_axiom(self):
        self.verdict["log"] = self.verdict["log"].replace("propext", "sorryAx")
        with self.assertRaisesRegex(ValueError, "forbidden"):
            module.accepted_axioms(self.verdict, self.lint, 0)

    def test_no_audit(self):
        self.verdict["log"] = ""
        with self.assertRaisesRegex(ValueError, "marker"):
            module.accepted_axioms(self.verdict, self.lint, 0)

    def test_mismatched_verdict(self):
        self.verdict["target"] = "Other"
        with self.assertRaisesRegex(ValueError, "identity"):
            module.accepted_axioms(self.verdict, self.lint, 0)

    def test_reject_failed_exit(self):
        with self.assertRaisesRegex(ValueError, "unsuccessfully"):
            module.accepted_axioms(self.verdict, self.lint, 2)

    def test_preflight_single_output(self):
        self.validate()
        result = subprocess.check_output([sys.executable, "-I", str(driver), "preflight", str(self.directory)], text=True)
        self.assertEqual(result, "checker_commit=" + self.request["checker_commit"] + "\n")

    def test_workflow_scope(self):
        obj = yaml.load(workflow.read_text(), Loader=yaml.BaseLoader)
        self.assertEqual(obj["on"], {"push": {"branches": ["research/math-fleet/w07"], "paths": ["research/math-fleet/workers/w07/verification/request.json"]}})
        self.assertEqual(obj["permissions"], {"contents": "read"})
        steps = obj["jobs"]["verify"]["steps"]
        for step in steps:
            if "uses" in step:
                self.assertRegex(step["uses"], r"@[a-f0-9]{40}$")
            if "checkout@" in step.get("uses", ""):
                self.assertEqual(step["with"]["persist-credentials"], "false")


if __name__ == "__main__":
    unittest.main()
