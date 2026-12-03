"""Adversarial driver checks only. These fixtures are not Lean verdicts."""
import copy
import json
from pathlib import Path
import tempfile
import unittest

import verify


HERE = Path(__file__).resolve().parent


class BoundedCheckerTests(unittest.TestCase):
    def setUp(self):
        self.request = json.loads((HERE / "request.json").read_text())

    def test_exact_request_and_real_static_lint(self):
        verify.validate_request(self.request)
        verify.inspect_lint(json.loads((HERE / "static-lint.json").read_text()), verify.EXPECTED_LINT)

    def test_unrelated_proof_cannot_retain_original_label(self):
        self.request["expected_lint"]["file"] = "proofs/unrelated.lean"
        with self.assertRaises(ValueError):
            verify.validate_request(self.request)

    def test_wrong_proof_bytes_are_not_saved_by_top_level_hash(self):
        self.request["inputs"][0]["sha256"] = "0" * 64
        with self.assertRaises(ValueError):
            verify.validate_request(self.request)

    def test_weakened_ancestor_hash_is_rejected(self):
        self.request["inputs"][1]["sha256"] = "1" * 64
        with self.assertRaises(ValueError):
            verify.validate_request(self.request)

    def test_missing_or_duplicate_ancestor_is_rejected(self):
        for mutate in (lambda rows: rows.pop(), lambda rows: rows.append(copy.deepcopy(rows[1]))):
            request = copy.deepcopy(self.request)
            mutate(request["inputs"])
            with self.assertRaises(ValueError):
                verify.validate_request(request)

    def test_omitted_checker_policy_is_rejected(self):
        self.request["trusted_checker_files"].pop()
        with self.assertRaises(ValueError):
            verify.validate_request(self.request)

    def test_byte_corruption_and_path_escape_are_rejected(self):
        with tempfile.TemporaryDirectory(dir=HERE) as tmp:
            root = Path(tmp)
            path = root / "proof.lean"
            original = b"exact reviewed bytes\n"
            path.write_bytes(original)
            expected = {"sha256": verify.digest(original), "bytes": len(original), "git_blob": verify.git_blob(original)}
            verify.checked_file(root, "proof.lean", expected)
            path.write_bytes(b"changed bytes\n")
            with self.assertRaises(ValueError):
                verify.checked_file(root, "proof.lean", expected)
            with self.assertRaises(ValueError):
                verify.checked_file(root, "../proof.lean", expected)

    def synthetic_verdict(self, report):
        return {**verify.EXPECTED_LINT, "ok": True, "errors": [], "verdict": "accepted",
                "reason": "kernel accepted; axioms within propext, Classical.choice, Quot.sound",
                "log": "OMA_AUDIT_" + "a" * 32 + "\nUnused-variable warning\n" + report}

    def test_final_axiom_report_allows_intervening_diagnostics(self):
        value = self.synthetic_verdict("'OMA.solution' depends on axioms: [propext,\nClassical.choice, Quot.sound]")
        self.assertEqual(set(verify.accepted_axioms(value, verify.EXPECTED_LINT, 0)), verify.ALLOWED_AXIOMS)

    def test_zero_axioms_is_valid(self):
        value = self.synthetic_verdict("'OMA.solution' does not depend on any axioms")
        self.assertEqual(verify.accepted_axioms(value, verify.EXPECTED_LINT, 0), [])

    def test_bad_verdict_cannot_be_relabeled_accepted(self):
        original = self.synthetic_verdict("'OMA.solution' depends on axioms: [propext]")
        mutations = [lambda v: v.update(verdict="rejected"), lambda v: v.update(target="OMA.other"),
                     lambda v: v.update(log="'OMA.solution' depends on axioms: [propext]"),
                     lambda v: v.update(log=v["log"].replace("[propext]", "[propext, sorryAx]")),
                     lambda v: v.update(log=v["log"] + "\n'OMA.solution' depends on axioms: [Quot.sound]")]
        for mutate in mutations:
            value = copy.deepcopy(original)
            mutate(value)
            with self.assertRaises(ValueError):
                verify.accepted_axioms(value, verify.EXPECTED_LINT, 0)
        with self.assertRaises(ValueError):
            verify.accepted_axioms(original, verify.EXPECTED_LINT, 1)


if __name__ == "__main__":
    unittest.main(verbosity=2)
