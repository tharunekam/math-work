"""Regression tests for native stock outputs. Fixtures do not run the W390 proof."""

import hashlib
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace
import unittest


# Verbatim accepted H1 output from W251 stock run 47534614549, used only for log parsing.
H1_AUDIT = "OMA_AUDIT_4f0e813ae73ce6b6b2522bb27f2a7402\n'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]"
PACKAGES = "mathlib\t0df444a360eaa60ab8c11dca51a86af692955474\nplausible\tb7eb3304aeae834b12dda98993a37f6a41f6f0bb\nLeanSearchClient\t5f4d51b81cbd3f6b32b156bfad9056621a040404\nimportGraph\t16f02aa7642864af59f1ff0e384a015994db9118\nproofwidgets\t4be2e3d5087eeb272cf5a8853b8f9dd025ef5957\naesop\t3448c0bcc5ce01b2d1546e483ec3620e32df3d0e\nQq\t92c15be17b7caf78c2ad767ec40f89052d908d81\nbatteries\t4488d40d070b9700d4d5a6aa342f0d40c31b2a2d\nCli\t6130a47896ce867c6a4a55373441e59e565bad0f\n"
COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
PROOF = b"-- synthetic observer fixture\n"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def banner(target):
    return f"Lean (version 4.33.1, {target}, commit {COMMIT}, Release)"


class NativeOutput(unittest.TestCase):
    def setUp(self):
        self.workspace = tempfile.TemporaryDirectory()
        self.addCleanup(self.workspace.cleanup)
        self.out = Path(self.workspace.name)
        self.packages = PACKAGES.encode("ascii")
        self.assertEqual(hashlib.sha256(self.packages).hexdigest(), validator.PACKAGES)

    def toolchain(self, triple, machine, package_bytes=None, **options):
        lean = banner(triple)
        (self.out / "lean-version.txt").write_bytes((lean + "\n").encode())
        (self.out / "packages.tsv").write_bytes(self.packages if package_bytes is None else package_bytes)
        receipt = {"lean": lean, "formal_conjectures": validator.FORMAL,
                   "mathlib": validator.MATHLIB, "platform": machine}
        validator.check_toolchain(receipt, self.out, **options)

    def test_synthetic_linux_arm_worker_contract(self):
        step = validator.STEP
        fields = {"file": validator.ITEM, "type": "step", "problem": step, "kind": "open", "polarity": "proof",
                  "theorem": "OMA.solution", "imports": "OMAReductions." + validator.MODULE, "errors": [],
                  "target": "OMA." + validator.MODULE + ".H2", "prerequisite": f"reductions/{validator.PARENT}.lean",
                  "needsReduction": validator.PARENT, "ok": True}
        sha = hashlib.sha256(PROOF).hexdigest()
        worker = "1" * 40
        machine = {"sysname": "Linux", "machine": "aarch64"}
        lean = banner("aarch64-unknown-linux-gnu")
        self.toolchain("aarch64-unknown-linux-gnu", machine)
        verdict = dict(fields, verdict="accepted",
                       reason="kernel accepted; axioms within propext, Classical.choice, Quot.sound", log=H1_AUDIT)
        receipt = {"worker_commit": worker, "checker": validator.CHECKER, "bytes": len(PROOF),
                   "proof_sha256": sha, "proof_path": validator.ITEM, "formal_conjectures": validator.FORMAL,
                   "mathlib": validator.MATHLIB, "lean": lean, "exit_code": 0, "verdict": verdict,
                   "platform": machine, "memory_scope": "Default hosted runner limit",
                   "command": ["bash", "tools/check.sh", validator.ITEM, "/fixture/results/verdict.json"],
                   "run": "https://github.com/tharunekam/math-work/actions/runs/123"}
        for name, obj in [("receipt.json", receipt), ("lint.json", fields), ("verdict.json", verdict),
                          ("assembly.json", {"sha256": sha, "proof": validator.ITEM, "bytes": len(PROOF),
                                             "modules": {"W390Canonical": "0" * 64}})]:
            (self.out / name).write_text(json.dumps(obj), encoding="utf-8")
        (self.out / "check.log").write_bytes(b"")
        (self.out / "exit-code.txt").write_text("0\n")
        (self.out / "candidate.sha256").write_text(f"{sha}  checker/{validator.ITEM}\n")
        (self.out / "memory-scope.txt").write_text("Default hosted runner limit\n")
        proof = self.out / "fixture.lean"
        proof.write_bytes(PROOF)
        args = SimpleNamespace(mode="worker", results=self.out, proof=proof, worker=worker, run_id=123,
                               fork_repo=None, fork_base=None, fork_head=None)
        self.assertEqual(validator.validate(args)["sha256"], sha)
        (self.out / "candidate.sha256").write_text(f"{sha}  unrelated.lean\n")
        with self.assertRaises(ValueError):
            validator.validate(args)

    def test_prior_accepted_h1_log(self):
        axioms, binding = validator.validate_output(H1_AUDIT, b"")
        self.assertEqual(axioms, ALLOWED)
        self.assertEqual(binding["kernel_log_sha256"],
                         "f55bdb5ee0a1ee1b72991e9085e05993c9ef5a73a6b1d3927bcfdc9fd474aaac")

    def test_linux_x86_and_arm(self):
        for machine, triple in [("x86_64", "x86_64-unknown-linux-gnu"),
                                ("aarch64", "aarch64-unknown-linux-gnu")]:
            with self.subTest(machine=machine):
                self.toolchain(triple, {"sysname": "Linux", "machine": machine})

    def test_arm_cannot_present_x86_lean(self):
        with self.assertRaises(ValueError):
            self.toolchain("x86_64-unknown-linux-gnu", {"sysname": "Linux", "machine": "aarch64"})

    def test_windows_package_transport(self):
        for bom in [b"", b"\xef\xbb\xbf"]:
            self.toolchain("x86_64-w64-windows-gnu", {"system": "Windows", "machine": "AMD64"},
                           bom + self.packages.replace(b"\n", b"\r\n"), windows=True)

    def test_wrong_package_revision_or_order(self):
        with self.assertRaises(ValueError):
            self.toolchain("arm64-apple-darwin24.6.0", "macOS-arm64",
                           b"\n".join(reversed(self.packages.splitlines())) + b"\n", macos=True)

    def test_captured_suffix_and_early_diagnostic(self):
        full = "a" * 6400 + "\n" + H1_AUDIT
        self.assertEqual(validator.validate_output(full[-6000:], b"", full)[0], ALLOWED)
        with self.assertRaises(ValueError):
            validator.validate_output(full[-6000:], b"")
        with self.assertRaises(ValueError):
            validator.validate_output(full[-6000:], b"", "warning: early diagnostic\n" + full)
        with self.assertRaises(ValueError):
            validator.validate_output("different", b"", full)

    def messages(self):
        output = H1_AUDIT.splitlines()
        audit_line = PROOF.count(b"\n") + 4
        return [{"fileName": "OMASubmission_123.lean", "severity": "information", "data": text,
                 "pos": {"line": line, "column": 0}} for text, line in zip(output, [audit_line - 1, audit_line])]

    def observe(self, messages):
        (self.out / "lean-messages.jsonl").write_bytes(
            b"\r\n".join(json.dumps(m).encode("utf-8") for m in messages) + b"\r\n")
        (self.out / "lean-diagnostics.log").write_bytes(H1_AUDIT.encode("utf-8") + b"\n")
        return validator.observed_kernel(self.out, PROOF)

    def test_full_observer_stream(self):
        output, binding = self.observe(self.messages())
        self.assertEqual(output, H1_AUDIT)
        self.assertEqual(binding["diagnostics_sha256"], hashlib.sha256((H1_AUDIT + "\n").encode()).hexdigest())

    def test_misplaced_audit_and_warning(self):
        messages = self.messages()
        messages[-1]["pos"]["line"] += 1
        with self.assertRaises(ValueError):
            self.observe(messages)
        messages = self.messages()
        messages.append({"severity": "warning", "data": "unused argument"})
        with self.assertRaises(ValueError):
            self.observe(messages)


if __name__ == "__main__":
    spec = importlib.util.spec_from_file_location("validator", sys.argv.pop(1))
    validator = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(validator)
    unittest.main(verbosity=2)
