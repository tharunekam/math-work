"""Native recovery fixtures exercise archive and source binding, without running Lean."""
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import sys
import unittest
import zipfile

script = Path(sys.argv.pop(1)).resolve()
spec = importlib.util.spec_from_file_location("w390_recovery", script)
recovery = importlib.util.module_from_spec(spec)
spec.loader.exec_module(recovery)

COMMIT = "a" * 40
MODULES = {"Good.lean": "1" * 64, "Failed.lean": "2" * 64}


def fixture():
    return {
        "commit": COMMIT,
        "scope": "registered",
        "passed": False,
        "files": {
            "Good.lean": {"sha256": MODULES["Good.lean"], "passed": True},
            "Failed.lean": {"sha256": MODULES["Failed.lean"], "passed": False,
                            "compile": {"exit": 1, "output": "Unsolved goal ℝ ✝"}},
        },
    }


def archive(report, duplicate=False):
    data = (json.dumps(report, ensure_ascii=False, indent=2) + "\n").encode()
    stream = io.BytesIO()
    with zipfile.ZipFile(stream, "w") as bundle:
        bundle.writestr("registered/helper-receipt.json", data)
        if duplicate:
            bundle.writestr("second/helper-receipt.json", data)
    result = stream.getvalue()
    return result, hashlib.sha256(result).hexdigest(), data


class RecoveryTests(unittest.TestCase):
    def test_exact_failed_unicode_receipt(self):
        zipped, digest, original = archive(fixture())
        data, report = recovery.read_receipt(zipped, digest, COMMIT, MODULES)
        self.assertEqual(data, original)
        self.assertFalse(report["passed"])
        self.assertIn("ℝ ✝", report["files"]["Failed.lean"]["compile"]["output"])

    def test_archive_digest_mismatch(self):
        zipped, _, _ = archive(fixture())
        with self.assertRaisesRegex(ValueError, "Archive digest"):
            recovery.read_receipt(zipped, "0" * 64, COMMIT, MODULES)

    def test_wrong_source_commit(self):
        zipped, digest, _ = archive(fixture())
        with self.assertRaisesRegex(ValueError, "Receipt revision"):
            recovery.read_receipt(zipped, digest, "b" * 40, MODULES)

    def test_wrong_module_hash(self):
        report = fixture()
        report["files"]["Good.lean"]["sha256"] = "3" * 64
        zipped, digest, _ = archive(report)
        with self.assertRaisesRegex(ValueError, "source binding"):
            recovery.read_receipt(zipped, digest, COMMIT, MODULES)

    def test_duplicate_receipt(self):
        zipped, digest, _ = archive(fixture(), duplicate=True)
        with self.assertRaisesRegex(ValueError, "exactly one"):
            recovery.read_receipt(zipped, digest, COMMIT, MODULES)

    def test_scope_and_aggregate_are_enforced(self):
        for key, value in (("scope", "all"), ("passed", True)):
            with self.subTest(key=key):
                report = fixture()
                report[key] = value
                zipped, digest, _ = archive(report)
                with self.assertRaises(ValueError):
                    recovery.read_receipt(zipped, digest, COMMIT, MODULES)


if __name__ == "__main__":
    unittest.main(verbosity=2)
