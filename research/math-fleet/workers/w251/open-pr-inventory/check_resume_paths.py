#!/usr/bin/env python3
"""Native Git integration tests for resume_paths.py.

Run: python3 check_resume_paths.py /path/to/resume_paths.py
The controller loads native_headers.py from its own directory. All test objects
are created in fresh temporary bare repositories. No network or refs are used.
"""
import importlib.util
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ENV = {
    **os.environ,
    "GIT_AUTHOR_NAME": "Native fixture",
    "GIT_AUTHOR_EMAIL": "fixture@example.invalid",
    "GIT_COMMITTER_NAME": "Native fixture",
    "GIT_COMMITTER_EMAIL": "fixture@example.invalid",
    "GIT_AUTHOR_DATE": "2000-01-01T00:00:00+0000",
    "GIT_COMMITTER_DATE": "2000-01-01T00:00:00+0000",
    "GIT_CONFIG_NOSYSTEM": "1",
    "GIT_CONFIG_GLOBAL": os.devnull,
    "GIT_NO_REPLACE_OBJECTS": "1",
    "GIT_GRAFT_FILE": os.devnull,
    "GIT_NO_LAZY_FETCH": "1",
    "GIT_TERMINAL_PROMPT": "0",
    "GIT_ALLOW_PROTOCOL": "",
}


def import_controller(path):
    spec = importlib.util.spec_from_file_location("w251_resume_under_test", path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


class NativePairTests(unittest.TestCase):
    controller = None
    controller_path = None
    auditor_path = None

    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix="w251-resume-native-")
        self.addCleanup(temporary.cleanup)
        self.repo = Path(temporary.name) / "objects.git"
        subprocess.run(["git", "init", "-q", "--bare", str(self.repo)],
                       check=True, env=ENV, capture_output=True)
        self.h = self.controller.load("native_headers")
        self.headers = self.h.GitHeaders(self.repo)
        self.addCleanup(self.headers.close)
        self.trees = {}

    def git(self, *args, data=None):
        return subprocess.run(
            ["git", "-C", str(self.repo), "-c", "protocol.allow=never", *args],
            input=data, capture_output=True, check=True, env=ENV,
            timeout=30).stdout

    def commit(self, name, *parents):
        blob = self.git("hash-object", "-w", "--stdin", data=(name + "\n").encode()).decode().strip()
        tree = self.git("mktree", data=("100644 blob " + blob + "\tmarker\n").encode()).decode().strip()
        args = ["commit-tree", tree]
        for parent in parents:
            args.extend(["-p", parent])
        oid = self.git(*args, data=(name + "\n").encode()).decode().strip()
        self.trees[oid] = tree
        return oid

    def broken_commit(self, name, *parents):
        tree = self.git("mktree", data=b"").decode().strip()
        lines = ["tree " + tree]
        lines.extend("parent " + parent for parent in parents)
        lines.extend([
            "author Native fixture <fixture@example.invalid> 946684800 +0000",
            "committer Native fixture <fixture@example.invalid> 946684800 +0000",
            "",
            name,
            "",
        ])
        return self.git("hash-object", "-w", "-t", "commit", "--stdin",
                        data="\n".join(lines).encode()).decode().strip()

    def certify(self, canonical, base, head, expected, *, expected_ahead=None):
        closure = self.h.build_base(canonical, self.headers)
        actual = set(self.git("merge-base", "--all", base, head).decode().split())
        self.assertEqual(actual, {expected})
        result = self.controller.authenticate_pair(
            self.h, self.headers, closure, self.repo, base, head)
        self.assertEqual(result["base"], base)
        self.assertEqual(result["head"], head)
        self.assertEqual(result["merge_base"], expected)
        self.assertEqual(result["merge_base_tree"], self.trees[expected])
        self.assertEqual(result["head_tree"], self.trees[head])
        self.assertEqual(result["ahead"], expected_ahead)
        return result


    def test_real_frozen_cache_loader(self):
        if self.auditor_path is None:
            self.skipTest("pass the frozen auditor checkout as the second argument")
        audit = self.controller.load_census_cache(self.auditor_path)
        self.assertEqual(audit.source_bindings["revision"], self.controller.AUDITOR_REVISION)
        self.assertEqual(audit.source_bindings["files"][self.controller.AUDITOR_PATH]["git_blob"],
                         self.controller.AUDITOR_BLOB)
        self.assertEqual(audit.source_bindings["files"]["tools/oma_publish.py"]["git_blob"],
                         self.controller.PUBLISHER_BLOB)
        expected_definitions = {
            "stamp": "bb3ac414b82b7b8b23325855686e945fe632d8013c14f4932ef4f1ed83862768",
            "packed": "ff2846627565df267ca9faea65186d86d600c76517f8b238755090f75dadf87a",
            "version": "1510638268ddafc1c96234e3e11bc2c557ebf011814e0f2d28be468494a9ce86",
            "Cache": "dedeef7eddc5169672b28a6c33d51874e931907b7e1066f2b3a5aadbf7e04065"
        }
        self.assertEqual(audit.source_bindings["definitions_sha256"], expected_definitions)
        self.assertEqual(audit.source_bindings["globals"],
                         ["__name__", "json", "sqlite3", "time", "oma.GIT_SHA"])
        self.assertEqual(audit.Cache.__module__, "verified_w68_audit")
        self.assertFalse(hasattr(audit, "oma"))
        row = {"number": 7, "baseRefOid": "1" * 40, "headRefOid": "2" * 40,
               "changedFiles": None}
        self.assertEqual(audit.version(row), (7, "1" * 40, "2" * 40))
        with self.assertRaises(ValueError):
            audit.version(dict(row, headRefOid="not-an-object"))
        cache = audit.Cache(self.repo / "fixture.sqlite")
        self.addCleanup(cache.db.close)
        paths = {"proofs/plain.lean", "proofs/raw-\udcff.lean"}
        cache.put(row, paths, method="git-authenticated-merkle", merge_base="3" * 40)
        cached = cache.get(row)
        self.assertIsNone(cached[0])
        self.assertEqual(cached[1], audit.packed(sorted(paths)))
        self.assertIn("\\udcff", cached[1])
        cache.put(row, paths, method="git-authenticated-merkle", merge_base="3" * 40)
        self.assertEqual(cache.db.execute("SELECT COUNT(*) FROM files_v1").fetchone(), (1,))
        self.assertEqual(cache.db.execute("SELECT method,merge_base,commits FROM receipts_v1").fetchone(),
                         ("git-authenticated-merkle", "3" * 40, None))
        with self.assertRaises(ValueError):
            cache.put(row, {"proofs/different.lean"})
        empty = dict(row, number=8, headRefOid="4" * 40)
        cache.put(empty, set(), method="git-authenticated-merkle", merge_base="1" * 40)
        self.assertEqual(cache.get(empty)[1], "[]")

    def test_real_frozen_loader_rejects_modified_dependencies(self):
        if self.auditor_path is None:
            self.skipTest("pass the frozen auditor checkout as the second argument")
        read_bytes = Path.read_bytes
        for relative in (self.controller.AUDITOR_PATH, "tools/oma_publish.py"):
            changed = (self.auditor_path / relative).resolve()
            def changed_read(path):
                raw = read_bytes(path)
                return raw + b"\n" if path.resolve() == changed else raw
            with mock.patch.object(Path, "read_bytes", new=changed_read):
                with self.assertRaisesRegex(ValueError, "changed frozen auditor dependency"):
                    self.controller.load_census_cache(self.auditor_path)
            def missing_read(path):
                if path.resolve() == changed:
                    raise FileNotFoundError(str(path))
                return read_bytes(path)
            with mock.patch.object(Path, "read_bytes", new=missing_read):
                with self.assertRaises(FileNotFoundError):
                    self.controller.load_census_cache(self.auditor_path)

    def test_helper_load_uses_controller_directory(self):
        expected = self.controller_path.with_name("native_headers.py").resolve()
        self.assertEqual(Path(self.h.__file__).resolve(), expected)
        self.assertIs(sys.modules[self.h.__name__], self.h)
        instance = self.h.CommitHeader("0" * 40, ())
        self.assertEqual(instance.parents, ())
        self.assertEqual(instance.tree, "0" * 40)

    def test_literal_chain_outside_canonical(self):
        canonical = self.commit("separate canonical root")
        base = self.commit("literal base")
        first = self.commit("literal first", base)
        head = self.commit("literal second", first)
        result = self.certify(canonical, base, head, base, expected_ahead=2)
        self.assertEqual(result["frontier"], (base,))

    def test_literal_identity_outside_canonical(self):
        canonical = self.commit("unrelated canonical")
        base = self.commit("identical base and head")
        self.certify(canonical, base, base, base, expected_ahead=0)

    def test_canonical_parent_contact(self):
        root = self.commit("root")
        parent = self.commit("canonical contact", root)
        main = self.commit("newer main", parent)
        head = self.commit("proposed change", parent)
        result = self.certify(main, main, head, parent)
        self.assertEqual(result["method"], "authenticated-closed-graph-native-merge-base")

    def test_contact_newer_than_requested_base(self):
        root = self.commit("root")
        old_base = self.commit("older requested base", root)
        newer = self.commit("newer canonical contact", old_base)
        main = self.commit("main", newer)
        head = self.commit("head contacts newer canonical", newer)
        self.certify(main, old_base, head, old_base)

    def test_divergent_older_base_inside_canonical_closure(self):
        root = self.commit("root")
        older = self.commit("requested older branch", root)
        other = self.commit("other branch", root)
        main = self.commit("canonical merge", older, other)
        head = self.commit("head on other branch", other)
        # The first canonical contact is 'other'. The requested base's unique
        # common ancestor with head is strictly earlier than that contact.
        self.certify(main, older, head, root)

    def test_divergent_unknown_base_stays_unresolved(self):
        root = self.commit("root")
        main = self.commit("canonical", root)
        base = self.commit("noncanonical base", root)
        head = self.commit("different proposed branch", root)
        self.assertEqual(self.git("merge-base", "--all", base, head).decode().split(), [root])
        closure = self.h.build_base(main, self.headers)
        with self.assertRaises(self.h.Unavailable):
            self.controller.authenticate_pair(
                self.h, self.headers, closure, self.repo, base, head)

    def test_nonlinear_unique_frontier(self):
        root = self.commit("root")
        contact = self.commit("dominant contact", root)
        main = self.commit("main", contact)
        left = self.commit("left head parent", contact)
        right = self.commit("right head parent", root)
        head = self.commit("nonlinear proposed merge", left, right)
        self.certify(main, main, head, contact)

    def test_nonlinear_ambiguous_bases(self):
        root = self.commit("root")
        left = self.commit("left", root)
        right = self.commit("right", root)
        main = self.commit("canonical crisscross merge", left, right)
        head = self.commit("proposed crisscross merge", right, left)
        self.assertEqual(set(self.git("merge-base", "--all", main, head).decode().split()),
                         {left, right})
        closure = self.h.build_base(main, self.headers)
        with self.assertRaisesRegex(self.h.Unavailable, "multiple|nonunique"):
            self.controller.authenticate_pair(
                self.h, self.headers, closure, self.repo, main, head)

    def test_incomparable_canonical_contacts_with_unique_older_base(self):
        root = self.commit("root")
        left = self.commit("left contact and requested base", root)
        right = self.commit("right contact", root)
        main = self.commit("canonical merge", left, right)
        head = self.commit("other merge of both contacts", right, left)
        self.assertEqual(set(self.git("merge-base", "--all", main, head).decode().split()),
                         {left, right})
        # Ambiguity relative to main does not imply ambiguity for this actual
        # requested base/head pair. Both head-parent chains are still complete.
        self.certify(main, left, head, left)

    def test_canonical_ancestor_head(self):
        root = self.commit("root")
        ancestor = self.commit("ancestor", root)
        main = self.commit("main", ancestor)
        self.certify(main, main, ancestor, ancestor)

    def test_missing_linear_parent_rejected_before_native_merge(self):
        root = self.commit("root")
        missing = "f" * 40
        head = self.broken_commit("missing linear parent", missing)
        closure = self.h.build_base(root, self.headers)
        with mock.patch.object(self.h, "native_git",
                               side_effect=AssertionError("native merge reached before closure")):
            with self.assertRaises(self.h.MissingHeader) as caught:
                self.controller.authenticate_pair(
                    self.h, self.headers, closure, self.repo, root, head)
        self.assertEqual(caught.exception.oid, missing)

    def test_missing_nonlinear_parent_rejected_before_native_merge(self):
        root = self.commit("root")
        missing = "e" * 40
        head = self.broken_commit("one missing merge parent", root, missing)
        closure = self.h.build_base(root, self.headers)
        with mock.patch.object(self.h, "native_git",
                               side_effect=AssertionError("native merge reached before closure")):
            with self.assertRaises(self.h.MissingHeader) as caught:
                self.controller.authenticate_pair(
                    self.h, self.headers, closure, self.repo, root, head)
        self.assertEqual(caught.exception.oid, missing)


def main():
    if len(sys.argv) not in (2, 3):
        raise SystemExit("usage: check_resume_paths.py /path/to/resume_paths.py [frozen-auditor]")
    path = Path(sys.argv[1]).resolve(strict=True)
    NativePairTests.controller_path = path
    if len(sys.argv) == 3:
        NativePairTests.auditor_path = Path(sys.argv[2]).resolve(strict=True)
    NativePairTests.controller = import_controller(path)
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(NativePairTests)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    raise SystemExit(0 if result.wasSuccessful() else 1)


if __name__ == "__main__":
    main()
