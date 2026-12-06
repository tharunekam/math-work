"""Synthetic native fixtures for the W390 macOS artifact adapter.

Run with: python -I test_macos_receipt.py PATH_TO_ADAPTER
"""

import hashlib
import importlib.util
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
import zipfile


def load_adapter(path):
    spec = importlib.util.spec_from_file_location("mac_receipt_under_test", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.macos_receipt


def json_bytes(obj):
    return (json.dumps(obj, ensure_ascii=False) + "\n").encode("utf-8")


class SyntheticMacOSReceipt(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        self.results = root / "results"
        self.results.mkdir()
        self.archive = root / "synthetic-artifact.zip"
        self.worker = "a" * 40
        self.run_id = 731234
        self.proof = b"-- synthetic fixture\n"
        item = "proofs/Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.H2.lean"
        lean = ("Lean (version 4.33.1, arm64-apple-darwin24.6.0, "
                "commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)")
        proof_hash = hashlib.sha256(self.proof).hexdigest()
        command = ["bash", "tools/check.sh", item, "/host/work/results/verdict.json"]
        verdict = {"verdict": "accepted"}
        self.receipt = {
            "worker": self.worker, "checker": "b" * 40, "formal": "c" * 40,
            "mathlib": "d" * 40, "lean": lean, "platform": "macOS-15.7-arm64-arm-64bit",
            "sha256": proof_hash, "bytes": len(self.proof), "command": command,
            "exit_code": 0, "verdict": verdict,
        }
        files = {
            "assembly.json": json_bytes({"proof": item, "sha256": proof_hash, "bytes": len(self.proof)}),
            "check.log": b"", "exit-code.txt": b"0\n",
            "lean-diagnostics.log": "synthetic \u211d\n".encode("utf-8"),
            "lean-messages.jsonl": json_bytes({"data": "synthetic message"}),
            "lean-version.txt": (lean + "\n").encode("utf-8"), "lint.json": b"{}\n",
            "packages.tsv": b"synthetic\tcommit\n", "receipt.json": json_bytes(self.receipt),
            "verdict.json": json_bytes(verdict),
        }
        buffer = io.BytesIO()
        with zipfile.ZipFile(buffer, "w", compression=zipfile.ZIP_DEFLATED) as package:
            for name, data in files.items():
                (self.results / name).write_bytes(data)
                package.writestr(name, data)
        payload = buffer.getvalue()
        self.archive.write_bytes(payload)
        self.metadata = {
            "id": 822, "url": "https://api.github.com/repos/tharunekam/math-work/actions/artifacts/822",
            "name": f"w390-arm64-{self.worker}-1", "size_in_bytes": len(payload),
            "digest": "sha256:" + hashlib.sha256(payload).hexdigest(),
            "workflow_run": {"id": self.run_id, "head_sha": self.worker,
                             "head_branch": "research/math-fleet/w390"},
        }
        self.expected = {
            "worker_commit": self.worker, "checker": "b" * 40, "formal_conjectures": "c" * 40,
            "mathlib": "d" * 40, "lean": lean, "proof_path": item, "proof_sha256": proof_hash,
            "bytes": len(self.proof), "command": command, "exit_code": 0, "verdict": verdict,
            "run": f"https://github.com/tharunekam/math-work/actions/runs/{self.run_id}",
        }

    def normalize(self):
        return macos_receipt(self.receipt, self.results, self.proof, self.worker,
                             self.run_id, self.metadata, self.archive)

    def test_success(self):
        self.assertEqual(self.normalize(), self.expected)

    def test_archive_digest_detects_same_size_change(self):
        data = bytearray(self.archive.read_bytes())
        data[10] ^= 1
        self.archive.write_bytes(data)
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            self.normalize()

    def test_wrong_run(self):
        self.metadata["workflow_run"]["id"] += 1
        with self.assertRaisesRegex(ValueError, "run"):
            self.normalize()

    def test_different_local_output_of_same_length(self):
        path = self.results / "lean-diagnostics.log"
        path.write_bytes(path.read_bytes().replace(b"synthetic", b"different"))
        with self.assertRaisesRegex(ValueError, "lean-diagnostics.log"):
            self.normalize()


if __name__ == "__main__":
    if len(sys.argv) < 2:
        raise SystemExit("usage: test_macos_receipt.py PATH_TO_ADAPTER")
    macos_receipt = load_adapter(sys.argv.pop(1))
    unittest.main()
