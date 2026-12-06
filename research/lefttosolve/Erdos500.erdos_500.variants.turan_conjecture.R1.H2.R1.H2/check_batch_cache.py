#!/usr/bin/env python3
"""Regression tests for check_batch.py cache/object identity and UTF-8 capture.

Usage: python -I -X utf8 check_batch_cache.py /path/to/check_batch.py

The cache cases use explicit process-result fixtures. The Unicode case executes
a real Python child.
"""
import contextlib
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

MODULE = None
TARGET = "W390Canonical.simultaneous_induced_removal"
FILE = "W390Canonical.lean"
OLD = b"import Mathlib\n-- old verified source\n"
NEW = b"import Mathlib\n-- changed source\n"


class TextCapture(io.StringIO):
    def reconfigure(self, **kwargs):
        pass


class CacheTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix="w390-cache-")
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.source = self.root / "source"
        self.source.mkdir()
        self.work = self.root / "work"
        self.work.mkdir()
        self.original_cwd = Path.cwd()
        os.chdir(self.work)
        self.addCleanup(os.chdir, self.original_cwd)
        self.compile_calls = 0
        self.audit_calls = 0
        self.serial = 0
        self.mode = "pass"
        self.source_bytes = OLD
        self.object_path = self.work / "W390Objects" / "W390Canonical.olean"
        self.cache_path = self.work / "W390Objects" / "records.json"
        self.last_result = None

    @staticmethod
    def object_bytes(source):
        return b"MOCK COMPILED OBJECT\0" + source

    def fake_command(self, argv):
        result = {"command": argv, "exit": 0, "output": ""}
        if "-o" in argv:
            self.compile_calls += 1
            path = Path(argv[argv.index("-o") + 1])
            path.write_bytes(self.object_bytes(self.source_bytes))
            if self.mode == "compile_exception":
                raise UnicodeDecodeError("utf-8", b"\xff", 0, 1, "mock decoder failure")
            if self.mode == "warning":
                result["output"] = "W390Canonical.lean:2:0: warning: fixture\n"
        elif str(argv[-1]).endswith("Audit.lean"):
            self.audit_calls += 1
            if self.mode == "audit_exception":
                raise OSError("mock audit process failure")
            axioms = "sorryAx" if self.mode == "audit_failure" else "propext, Classical.choice"
            result["output"] = f"'{TARGET}' depends on axioms: [{axioms}]\n"
        elif argv == ["lean", "--version"]:
            result["output"] = "MOCK Lean version for cache control-flow fixture\n"
        elif str(argv[-1]) != "W390Warm.lean":
            raise AssertionError(f"unexpected command {argv!r}")
        return result

    def run_pass(self, source=OLD, mode="pass", selected=False):
        self.serial += 1
        self.source_bytes, self.mode = source, mode
        (self.source / FILE).write_bytes(source)
        (self.source / "helpers.json").write_text(
            json.dumps({FILE: [TARGET]}), encoding="utf-8")
        (self.source / "candidate-binding.json").write_text(
            json.dumps({"modules": {"W390Canonical": hashlib.sha256(source).hexdigest()}}),
            encoding="utf-8")
        destination = self.root / f"pass-{self.serial}"
        self.last_result = destination / "helper-receipt.json"
        flags = ["--roots", "W390Canonical"] if selected else ["--registered-only"]
        argv = ["check_batch.py", str(self.source), str(destination), "1" * 40, *flags]
        with patch.object(MODULE, "command", side_effect=self.fake_command), \
                patch.object(sys, "argv", argv), \
                patch.dict(os.environ, {"FORMAL": "2" * 40, "MATHLIB": "3" * 40}), \
                contextlib.redirect_stdout(TextCapture()), \
                contextlib.redirect_stderr(TextCapture()):
            MODULE.main()
        return json.loads(self.last_result.read_text(encoding="utf-8"))

    def assert_current_object(self, source):
        self.assertEqual(self.object_path.read_bytes(), self.object_bytes(source))
        cached = json.loads(self.cache_path.read_text(encoding="utf-8"))[FILE]
        self.assertEqual(cached["object_sha256"],
                         hashlib.sha256(self.object_path.read_bytes()).hexdigest())

    def test_selected_closure_keeps_dependencies_and_excludes_other_roots(self):
        files = {"W390Leaf.lean": ["leaf"], "W390Mid.lean": ["mid"],
                 "W390Root.lean": ["root"], "W390Other.lean": ["other"]}
        imports = {"W390Leaf.lean": "import Mathlib\n", "W390Mid.lean": "import W390Leaf\n",
                   "W390Root.lean": "import W390Mid\nimport W390Leaf\n"}
        for name, content in imports.items():
            (self.source / name).write_text(content, encoding="utf-8")
        selected = MODULE.select_roots(self.source, files, ["W390Root", "W390Mid"])
        self.assertEqual(list(selected), ["W390Leaf.lean", "W390Mid.lean", "W390Root.lean"])
        self.assertEqual(selected["W390Mid.lean"], ["mid"])
        (self.source / "W390Mid.lean").write_text("import W390Missing\n", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "W390Missing"):
            MODULE.select_roots(self.source, files, ["W390Root"])
        with self.assertRaises(ValueError):
            MODULE.select_roots(self.source, files, ["../W390Root"])

    def test_selected_receipt_binds_roots_and_has_its_own_scope(self):
        report = self.run_pass(selected=True)
        self.assertEqual(report["scope"], "selected")
        self.assertEqual(report["roots"], ["W390Canonical"])
        self.assertTrue(report["passed"])
        self.assertEqual(list(report["files"]), [FILE])

    def test_unchanged_success_reuses_authenticated_object(self):
        self.assertTrue(self.run_pass()["passed"])
        self.assertTrue(self.run_pass()["passed"])
        self.assertEqual(self.compile_calls, 1)
        self.assertEqual(self.audit_calls, 1)
        self.assert_current_object(OLD)

    def test_failed_audit_then_revert_rebuilds(self):
        self.assertTrue(self.run_pass()["passed"])
        failed = self.run_pass(NEW, "audit_failure")
        self.assertFalse(failed["passed"])
        self.assertEqual(self.object_path.read_bytes(), self.object_bytes(NEW))
        reverted = self.run_pass()
        self.assertTrue(reverted["passed"])
        self.assertEqual(self.compile_calls, 3)
        self.assert_current_object(OLD)

    def test_compile_exception_then_revert_rebuilds(self):
        self.assertTrue(self.run_pass()["passed"])
        with self.assertRaises(UnicodeDecodeError):
            self.run_pass(NEW, "compile_exception")
        self.assertFalse(self.last_result.exists())
        self.assertEqual(self.object_path.read_bytes(), self.object_bytes(NEW))
        self.assertTrue(self.run_pass()["passed"])
        self.assertEqual(self.compile_calls, 3)
        self.assert_current_object(OLD)

    def test_audit_exception_then_revert_rebuilds(self):
        self.assertTrue(self.run_pass()["passed"])
        with self.assertRaises(OSError):
            self.run_pass(NEW, "audit_exception")
        self.assertFalse(self.last_result.exists())
        self.assertEqual(self.object_path.read_bytes(), self.object_bytes(NEW))
        self.assertTrue(self.run_pass()["passed"])
        self.assertEqual(self.compile_calls, 3)
        self.assert_current_object(OLD)

    def test_failed_cache_replace_preserves_old_json_and_rebuilds(self):
        self.assertTrue(self.run_pass()["passed"])
        previous = self.cache_path.read_bytes()
        temporary = self.cache_path.with_name(self.cache_path.name + ".tmp")
        replace = Path.replace

        def fail_replace(path, target):
            if path.samefile(temporary) and Path(target).samefile(self.cache_path):
                raise OSError("fixture: cache replace interrupted")
            return replace(path, target)

        with patch.object(Path, "replace", new=fail_replace):
            with self.assertRaisesRegex(OSError, "fixture: cache replace interrupted"):
                self.run_pass(NEW)
        self.assertFalse(self.last_result.exists())
        self.assertEqual(self.cache_path.read_bytes(), previous)
        self.assertIsInstance(json.loads(self.cache_path.read_text(encoding="utf-8")), dict)
        self.assertEqual(self.object_path.read_bytes(), self.object_bytes(NEW))
        self.assertTrue(self.run_pass()["passed"])
        self.assertEqual(self.compile_calls, 3)
        self.assert_current_object(OLD)

    def test_legacy_entry_rebuilds_once(self):
        self.assertTrue(self.run_pass()["passed"])
        cache = json.loads(self.cache_path.read_text(encoding="utf-8"))
        cache[FILE].pop("object_sha256", None)
        self.cache_path.write_text(json.dumps(cache), encoding="utf-8")
        self.assertTrue(self.run_pass()["passed"])
        self.assertTrue(self.run_pass()["passed"])
        self.assertEqual(self.compile_calls, 2)
        self.assert_current_object(OLD)

    def test_changed_object_rebuilds(self):
        self.assertTrue(self.run_pass()["passed"])
        self.object_path.write_bytes(b"foreign partial object")
        self.assertTrue(self.run_pass()["passed"])
        self.assertEqual(self.compile_calls, 2)
        self.assert_current_object(OLD)

    def test_warning_stays_failed_on_cache_reuse(self):
        self.assertFalse(self.run_pass(OLD, "warning")["passed"])
        self.assertFalse(self.run_pass(OLD, "pass")["passed"])
        self.assertEqual(self.compile_calls, 1)
        self.assert_current_object(OLD)

    def test_real_utf8_child_preserves_nonzero_exit(self):
        expected = "\u211d \u271d\n"
        program = ("import sys; sys.stdout.buffer.write("
                   + repr(expected.encode("utf-8")) + "); raise SystemExit(7)")
        result = MODULE.command([sys.executable, "-I", "-c", program])
        self.assertEqual(result["exit"], 7)
        self.assertEqual(result["output"], expected)


def main():
    global MODULE
    if len(sys.argv) != 2:
        raise SystemExit("usage: check_batch_cache.py /path/to/check_batch.py")
    path = Path(sys.argv[1]).resolve(strict=True)
    spec = importlib.util.spec_from_file_location("w390_batch_cache_under_test", path)
    MODULE = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = MODULE
    spec.loader.exec_module(MODULE)
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(CacheTests)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    raise SystemExit(0 if result.wasSuccessful() else 1)


if __name__ == "__main__":
    main()
