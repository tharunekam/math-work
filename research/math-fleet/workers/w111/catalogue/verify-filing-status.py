"""Exercise filing decisions for partial, refuted, fully nested and already credited reductions."""
from pathlib import Path
import subprocess
import tempfile
import unittest

from filing_status import CanonicalFilings


class FilingStatusTest(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.git("init", "-q")
        (self.root / "reductions").mkdir()
        (self.root / "proofs").mkdir()
        self.reduction("Partial.R1", 2)
        self.proof("Partial.R1.H1")
        self.reduction("Refuted.R1", 2)
        self.proof("Refuted.R1.H1")
        self.proof("Refuted.R1.H2", "disproof")
        self.reduction("Nested.R1", 2)
        self.reduction("Nested.R1.H2.R2", 1)
        self.proof("Nested.R1.H1")
        self.proof("Nested.R1.H2.R2.H1")
        self.git("add", "reductions", "proofs")
        self.git("-c", "user.name=Verification", "-c", "user.email=verify@example.invalid",
                 "commit", "-qm", "Synthetic canonical tree")
        self.tree = CanonicalFilings(self.root)

    def git(self, *args):
        subprocess.run(["git", "-C", self.root, *args], check=True, stdout=subprocess.DEVNULL)

    def reduction(self, name, count):
        hypotheses = [f"H{i}" for i in range(1, count + 1)]
        body = "".join(f"def {h} : Prop := True\n" for h in hypotheses)
        body += "theorem main : " + " → ".join([*hypotheses, "True"]) + " := by trivial\n"
        (self.root / "reductions" / f"{name}.lean").write_text(body)

    def proof(self, name, polarity="solution"):
        source = f"theorem OMA.{polarity} : True := by trivial\n"
        (self.root / "proofs" / f"{name}.lean").write_text(source)

    def status(self, key, record=None):
        return self.tree.disposition(key, {"id": key, "solution": record})["status"]

    def test_missing_and_disproved_hypotheses(self):
        self.assertEqual(self.status("Partial"), "uncovered")
        self.assertEqual(self.status("Refuted"), "uncovered")

    def test_proposal_and_reported_closure(self):
        proposal = {"agent": "reduction", "pr_url": "https://example.test/pull/1"}
        self.assertEqual(self.status("Partial", proposal), "uncovered")
        closed = dict(proposal, pr_url=proposal["pr_url"] + "#closed")
        self.assertEqual(self.status("Partial", closed), "site-outcome-awaiting-canonical-verification")

    def test_recursive_proof_and_ancestor(self):
        self.assertEqual(self.status("Nested"), "reduction-complete")
        self.assertEqual(len(self.tree.proof_tree("Nested")), 4)
        self.assertEqual(self.status("Nested.R3.H1"), "covered-ancestor")


if __name__ == "__main__":
    unittest.main()
