"""Run the native-Windows stock receipt contract against synthetic artifact bytes."""

import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import unittest


STEP = "Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.H2"
ITEM = f"proofs/{STEP}.lean"
BASE = "260fbde34199a7986dcd064a35a76cee9e7cf80b"
WORKER = "1" * 40
CHECKER = "86418813a1ec40ac6f59c89920c7201c5788af1a"
ADAPTER = "dd850da7c8f3f5da7355c4ee3038c4a99a6b48d6779f71c4b3725f832f9a6dcd"
TESTS = ["isolated_utf8", "unicode_lf", "binary_untouched", "binary_stdin",
         "text_stdin_lf_policy", "command_argv", "exit_status", "script_mode"]


def object_hash(kind, content):
    return hashlib.sha1(f"{kind} {len(content)}\0".encode("ascii") + content).hexdigest()


def make_case(directory):
    proof = "-- fixture ℝ\n".encode("utf-8")
    proof_sha = hashlib.sha256(proof).hexdigest()
    who = "Math Fleet W390 <w390@math-fleet.invalid> 1796443200 +0000"
    commit = (f"tree {'2' * 40}\nparent {BASE}\nauthor {who}\ncommitter {who}\n\n"
              "Erdos500: stage the induced-removal candidate for upstream verification\n").encode("ascii")
    adapter = {"adapter_bytes": 1655, "adapter_sha256": ADAPTER, "platform": "win32",
               "python": "3.12.10 (fixture interpreter)", "passed": TESTS[:]}
    oid = object_hash("commit", commit)
    (directory / "candidate-commit.txt").write_bytes(commit)
    (directory / "candidate-commit.sha").write_bytes((oid + "\n").encode())
    (directory / "checker-blob.txt").write_bytes((CHECKER + "\n").encode())
    (directory / "candidate.sha256").write_bytes((proof_sha + "  checker/" + ITEM + "\n").encode())
    (directory / "adapter-tests.json").write_bytes(
        b"\xef\xbb\xbf" + (json.dumps(adapter) + "\r\n").encode())
    receipt = {
        "worker_commit": WORKER, "canonical_base": BASE, "checked_commit": oid,
        "proof_path": ITEM.replace("/", "\\"), "proof_sha256": proof_sha,
        "proof_git_blob": object_hash("blob", proof), "proof_bytes": len(proof),
        "checker_blob": CHECKER,
        "checker_sha256": "28dd2e8934f27c1029a5b8a24637c8c8082c22171a6688e9ca36c373f9854fcf",
        "memory_scope": "Default native Windows hosted runner limits",
        "platform": {"machine": "AMD64", "system": "Windows", "version": "10.0.0"},
        "python": "3.12.10", "python_adapter_sha256": ADAPTER, "python_adapter_tests": adapter,
        "command": ["bash", "tools/check.sh", ITEM, "D:/a/math-work/math-work/results/verdict.json"],
        "verdict": {"log": "raw\r\nfixture"}, "exit_code": 0,
    }
    return receipt, proof


class WindowsReceiptTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix="w390-win-")
        self.addCleanup(temporary.cleanup)
        self.base = Path(temporary.name)
        self.receipt, self.proof = make_case(self.base)

    def normalize(self):
        return NORMALIZE(self.receipt, self.base, self.proof, WORKER)

    def test_exact_raw_bindings_and_input_immutable(self):
        before = copy.deepcopy(self.receipt)
        result = self.normalize()
        self.assertEqual(self.receipt, before)
        self.assertEqual(result["checker"], BASE)
        self.assertEqual(result["proof_path"], ITEM)
        self.assertEqual(result["bytes"], len(self.proof))
        self.assertEqual(result["windows_staging"]["tree"], "2" * 40)
        self.assertEqual(result["windows_staging"]["checked_commit"], before["checked_commit"])
        self.assertEqual(result["command"], before["command"])
        self.assertEqual(result["verdict"], before["verdict"])

    def test_raw_commit_not_line_normalized(self):
        path = self.base / "candidate-commit.txt"
        path.write_bytes(path.read_bytes().replace(b"\n", b"\r\n"))
        with self.assertRaisesRegex(ValueError, "raw candidate commit"):
            self.normalize()

    def test_rehashed_second_parent_still_rejected(self):
        path = self.base / "candidate-commit.txt"
        data = path.read_bytes().replace(b"\nauthor ", b"\nparent " + b"3" * 40 + b"\nauthor ")
        path.write_bytes(data)
        self.receipt["checked_commit"] = object_hash("commit", data)
        (self.base / "candidate-commit.sha").write_text(self.receipt["checked_commit"] + "\n")
        with self.assertRaisesRegex(ValueError, "canonical parent"):
            self.normalize()

    def test_adapter_requires_eight_exact_cases(self):
        self.receipt["python_adapter_tests"]["passed"].pop()
        (self.base / "adapter-tests.json").write_text(json.dumps(self.receipt["python_adapter_tests"]))
        with self.assertRaisesRegex(ValueError, "eight-case"):
            self.normalize()

    def test_adapter_artifact_must_equal_receipt(self):
        self.receipt["python_adapter_tests"]["platform"] = "linux"
        with self.assertRaisesRegex(ValueError, "adapter"):
            self.normalize()

    def test_native_path_is_exact(self):
        for value in (ITEM, "proofs\\bad\\..\\" + STEP + ".lean"):
            with self.subTest(path=value), self.assertRaisesRegex(ValueError, "proof path"):
                self.receipt["proof_path"] = value
                self.normalize()

    def test_source_and_checksum_fail_independently(self):
        self.proof += b"x"
        with self.assertRaisesRegex(ValueError, "proof identity"):
            self.normalize()
        self.proof = self.proof[:-1]
        path = self.base / "candidate.sha256"
        path.write_bytes(path.read_bytes().replace(b"checker/", b"extra/"))
        with self.assertRaisesRegex(ValueError, "checksum"):
            self.normalize()

    def test_checker_record_must_match_raw_git_oid(self):
        (self.base / "checker-blob.txt").write_bytes(b"0" * 40 + b"\r\n")
        with self.assertRaisesRegex(ValueError, "checker identity"):
            self.normalize()

    def test_original_command_and_diagnostics_preserved(self):
        self.receipt["verdict"]["log"] = "raw\r\nnon-ASCII ℝ"
        self.assertEqual(self.normalize()["verdict"]["log"], self.receipt["verdict"]["log"])


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python test_stock_windows.py <path to source with windows_receipt>")
    path = Path(sys.argv[1]).resolve(strict=True)
    spec = importlib.util.spec_from_file_location("stock_windows_fixture_target", path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    NORMALIZE = module.windows_receipt
    unittest.main(argv=[sys.argv[0]], verbosity=2)
