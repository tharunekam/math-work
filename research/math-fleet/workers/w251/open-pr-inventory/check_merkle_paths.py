"""Run offline native-Git fixtures against a positional merkle_paths.py source.

Usage: python check_merkle_paths.py /path/to/merkle_paths.py
All repositories and the file:// fetch server are temporary local fixtures.
The timeout fixtures inject a sleeping native Git alias into the requested operation.
Successful JSON on stdout binds the checked source and native Git version.
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
import random
import shlex
import subprocess
import sys
import tempfile
import time
import unittest
import zlib
from pathlib import Path
from unittest.mock import patch


MOD = None
SOURCE = None
EVIDENCE = {}
ENV = dict(os.environ, LC_ALL="C", GIT_NO_REPLACE_OBJECTS="1",
           GIT_NO_LAZY_FETCH="1", GIT_TERMINAL_PROMPT="0",
           GIT_CONFIG_NOSYSTEM="1")


def git(repo, *args, data=None, check=True):
    p = subprocess.run(["git", "-C", str(repo), *args], input=data,
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=ENV)
    if check and p.returncode:
        raise AssertionError("native Git failed: " + repr(args) + "\n" +
                             p.stderr.decode("utf-8", "replace"))
    return p


def init(repo, object_format="sha1"):
    repo.mkdir()
    p = git(repo, "init", "--bare", "--quiet", "--object-format=" + object_format, check=False)
    if p.returncode:
        if object_format == "sha256":
            raise unittest.SkipTest("native Git cannot initialize sha256")
        raise AssertionError("native Git cannot initialize fixture: " + p.stderr.decode("utf-8", "replace"))
    for key, value in (("uploadpack.allowFilter", "true"),
                       ("uploadpack.allowAnySHA1InWant", "true"),
                       ("uploadpack.allowReachableSHA1InWant", "true")):
        git(repo, "config", key, value)
    return repo


def object_write(repo, kind, body):
    oid = git(repo, "hash-object", "-w", "-t", kind, "--stdin", data=body).stdout.strip().decode()
    fmt = git(repo, "rev-parse", "--show-object-format").stdout.strip().decode()
    expected = hashlib.new(fmt, kind.encode() + b" " + str(len(body)).encode() + b"\0" + body)
    if oid != expected.hexdigest():
        raise AssertionError("native fixture object disagrees with independent object hash")
    return oid


def tree(repo, entries):
    rows = []
    for name, (mode, oid) in entries.items():
        kind = b"tree" if mode == b"40000" else b"commit" if mode == b"160000" else b"blob"
        rows.append(mode + b" " + kind + b" " + oid.encode() + b"\t" + name + b"\0")
    return git(repo, "mktree", "--missing", "-z", data=b"".join(rows)).stdout.strip().decode()


def commit(repo, root, parent=None, message=b"fixture"):
    body = b"tree " + root.encode() + b"\n"
    if parent is not None:
        body += b"parent " + parent.encode() + b"\n"
    body += (b"author Fixture <fixture@example.invalid> 1700000000 +0000\n"
             b"committer Fixture <fixture@example.invalid> 1700000000 +0000\n\n" + message + b"\n")
    return object_write(repo, "commit", body)


def raw_paths(repo, old, new):
    p = git(repo, "diff-tree", "-r", "--no-renames", "--no-commit-id",
            "--name-only", "-z", old, new)
    rows = p.stdout.split(b"\0")
    if rows[-1] != b"":
        raise AssertionError("native diff-tree emitted an unterminated path vector")
    return tuple(sorted(set(rows[:-1])))


def result_bytes(result):
    return None if result.paths is None else tuple(p.encode("utf-8", "surrogateescape") for p in result.paths)


def copy_objects(source, target, ids):
    for oid in sorted(set(ids)):
        kind = git(source, "cat-file", "-t", oid).stdout.strip().decode()
        body = git(source, "cat-file", kind, oid).stdout
        if object_write(target, kind, body) != oid:
            raise AssertionError("native copy changed object identity")


def present(repo, oid):
    p = git(repo, "cat-file", "--batch-check", data=oid.encode() + b"\n", check=False)
    return p.returncode == 0 and p.stdout.startswith(oid.encode() + b" ") and b" missing" not in p.stdout


def slow_git_args():
    """Invoke a real native Git child tree without an executable fixture file."""
    python = shlex.quote(Path(sys.executable).resolve().as_posix())
    body = shlex.quote("import time; time.sleep(30)")
    return ["-c", "alias.merkle-fixture-sleep=!" + python + " -c " + body,
            "merkle-fixture-sleep"]


class Fixture:
    def __init__(self, parent, object_format="sha1"):
        self.repo = init(parent / "origin.git", object_format)
        self.trees = set()
        self.old_blob = object_write(self.repo, "blob", b"old\n")
        self.new_blob = object_write(self.repo, "blob", b"new\n")
        self.same_blob = object_write(self.repo, "blob", b"same bytes\n")
        self.link_old = object_write(self.repo, "blob", b"old-target")
        self.link_new = object_write(self.repo, "blob", b"new-target")
        self.empty = self.mk({})
        self.sub_old = commit(self.repo, self.empty, message=b"submodule old")
        self.sub_new = commit(self.repo, self.empty, self.sub_old, b"submodule new")
        untouched_inner = self.mk({b"deep-leaf": (b"100644", self.same_blob)})
        self.untouched = self.mk({b"deep": (b"40000", untouched_inner)})
        self.untouched_trees = {untouched_inner, self.untouched}
        deleted_inner = self.mk({b"gone": (b"100644", self.old_blob)})
        deleted = self.mk({b"nested": (b"40000", deleted_inner)})
        added_inner = self.mk({b"new-leaf": (b"100644", self.new_blob)})
        added = self.mk({b"nested": (b"40000", added_inner)})
        old_swap_dir = self.mk({b"nested": (b"40000", deleted_inner),
                                b"regular": (b"100644", self.old_blob)})
        new_swap_dir = self.mk({b"nested": (b"40000", added_inner),
                                b"regular": (b"100755", self.new_blob)})
        self.old_tree = self.mk({
            b"plain": (b"100644", self.old_blob),
            b"executable": (b"100644", self.same_blob),
            b"symlink": (b"120000", self.link_old),
            b"regular-to-link": (b"100644", self.same_blob),
            b"link-to-regular": (b"120000", self.same_blob),
            b"submodule": (b"160000", self.sub_old),
            b"renamed-from": (b"100644", self.same_blob),
            b"file-to-directory": (b"100644", self.old_blob),
            b"directory-to-file": (b"40000", old_swap_dir),
            b"deleted": (b"40000", deleted),
            b"unchanged": (b"40000", self.untouched),
            b"line\nbreak": (b"100644", self.old_blob),
            b"tab\tname": (b"100644", self.old_blob),
            b"raw-\xff": (b"100644", self.old_blob),
            "café".encode(): (b"100644", self.old_blob),
            b"prefix.": (b"100644", self.same_blob),
            b"prefix": (b"40000", deleted),
        })
        self.new_tree = self.mk({
            b"plain": (b"100644", self.new_blob),
            b"executable": (b"100755", self.same_blob),
            b"symlink": (b"120000", self.link_new),
            b"regular-to-link": (b"120000", self.same_blob),
            b"link-to-regular": (b"100755", self.same_blob),
            b"submodule": (b"160000", self.sub_new),
            b"renamed-to": (b"100644", self.same_blob),
            b"file-to-directory": (b"40000", new_swap_dir),
            b"directory-to-file": (b"100644", self.new_blob),
            b"added": (b"40000", added),
            b"unchanged": (b"40000", self.untouched),
            b"line\nbreak": (b"100644", self.new_blob),
            b"tab\tname": (b"100644", self.new_blob),
            b"raw-\xff": (b"100644", self.new_blob),
            "café".encode(): (b"100644", self.new_blob),
            b"prefix.": (b"100644", self.new_blob),
            b"prefix": (b"40000", added),
        })
        self.old = commit(self.repo, self.old_tree)
        self.new = commit(self.repo, self.new_tree, self.old)
        self.same_root = commit(self.repo, self.new_tree, self.new, b"same tree, new commit")
        git(self.repo, "update-ref", "refs/heads/main", self.same_root)
        self.expected = raw_paths(self.repo, self.old, self.new)

    def mk(self, entries):
        oid = tree(self.repo, entries)
        self.trees.add(oid)
        return oid

    def changed_tree_ids(self):
        return self.trees - self.untouched_trees

    def new_repo(self, parent, name):
        fmt = git(self.repo, "rev-parse", "--show-object-format").stdout.strip().decode()
        return init(parent / name, fmt)


class MerkleFixtures(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="merkle-paths-")
        self.parent = Path(self.temp.name)
        self.fx = Fixture(self.parent)

    def tearDown(self):
        self.temp.cleanup()

    def assert_vector(self, result, expected=None):
        self.assertTrue(result.complete, result.errors)
        self.assertEqual(result.errors, ())
        self.assertEqual(result_bytes(result), self.fx.expected if expected is None else expected)

    def test_native_vectors_and_special_paths(self):
        fx = self.fx
        pairs = {"forward": (fx.old, fx.new), "reverse": (fx.new, fx.old),
                 "same_commit": (fx.old, fx.old), "same_tree": (fx.new, fx.same_root)}
        stats = {}
        results = MOD.compare_commit_pairs(fx.repo, None, pairs, stats=stats)
        self.assert_vector(results["forward"])
        self.assert_vector(results["reverse"])
        self.assert_vector(results["same_commit"], ())
        self.assert_vector(results["same_tree"], ())
        for path in (b"renamed-from", b"renamed-to", b"added/nested/new-leaf",
                     b"deleted/nested/gone", b"file-to-directory",
                     b"file-to-directory/nested/new-leaf", b"directory-to-file",
                     b"directory-to-file/nested/gone", b"raw-\xff",
                     b"line\nbreak", b"executable", b"submodule"):
            self.assertIn(path, fx.expected)
        self.assertGreater(stats["equal_tree_pairs"], 0)
        self.assertEqual(stats.get("fetch_batches", 0), 0)
        self.assertEqual(stats["hashed_commits"], 3)
        tree_result = MOD.compare_tree_pairs(fx.repo, None, {"tree": (fx.old_tree, fx.new_tree)})
        self.assert_vector(tree_result["tree"])
        EVIDENCE["native_changed_paths"] = len(fx.expected)

    def test_prunes_unavailable_unchanged_trees_and_never_needs_leaf_bodies(self):
        fx = self.fx
        sparse = fx.new_repo(self.parent, "sparse.git")
        copy_objects(fx.repo, sparse, fx.changed_tree_ids() | {fx.old, fx.new})
        self.assertFalse(present(sparse, fx.untouched))
        self.assertFalse(present(sparse, fx.old_blob))
        self.assertFalse(present(sparse, fx.sub_old))
        stats = {}
        out = MOD.compare_commit_pairs(sparse, None, {"sparse": (fx.old, fx.new)}, stats=stats)
        self.assert_vector(out["sparse"])
        self.assertGreater(stats["equal_tree_pairs"], 0)
        self.assertEqual(stats.get("fetch_batches", 0), 0)
        EVIDENCE["missing_unchanged_subtree_pruned"] = True

    def test_missing_child_fails_only_affected_record_without_partial_paths(self):
        fx = self.fx
        missing = "12" * 20
        self.assertFalse(present(fx.repo, missing))
        broken = tree(fx.repo, {b"unavailable": (b"40000", missing),
                               b"already-seen": (b"100644", fx.new_blob)})
        results = MOD.compare_tree_pairs(fx.repo, None, {
            "good": (fx.old_tree, fx.new_tree), "bad": (fx.empty, broken)})
        self.assert_vector(results["good"])
        self.assertIsNone(results["bad"].paths)
        self.assertTrue(results["bad"].errors)
        EVIDENCE["partial_vector_hidden"] = True

    def test_native_hash_corruption_wrong_type_and_invalid_oid(self):
        fx = self.fx
        sparse = fx.new_repo(self.parent, "corrupt.git")
        copy_objects(fx.repo, sparse, fx.trees | {fx.new_blob, fx.old, fx.new})
        raw = git(fx.repo, "cat-file", "tree", fx.new_tree).stdout
        wrong_body = b"tree " + str(len(raw)).encode() + b"\0" + raw
        destination = sparse / "objects" / fx.old_tree[:2] / fx.old_tree[2:]
        destination.chmod(0o600)
        destination.write_bytes(zlib.compress(wrong_body))
        out = MOD.compare_tree_pairs(sparse, None, {
            "corrupt": (fx.old_tree, fx.new_tree), "good": (fx.empty, fx.new_tree),
            "wrong_kind": (fx.empty, fx.new_blob), "zero": ("0" * 40, fx.empty)})
        self.assertIsNone(out["corrupt"].paths)
        self.assertTrue(any("hash mismatch" in s or "unreadable native object" in s
                            or "unavailable" in s for s in out["corrupt"].errors))
        self.assert_vector(out["good"], raw_paths(fx.repo, fx.empty, fx.new_tree))
        self.assertIsNone(out["wrong_kind"].paths)
        self.assertIsNone(out["zero"].paths)
        raw_commit = git(fx.repo, "cat-file", "commit", fx.new).stdout
        commit_path = sparse / "objects" / fx.old[:2] / fx.old[2:]
        commit_path.chmod(0o600)
        commit_path.write_bytes(zlib.compress(b"commit " + str(len(raw_commit)).encode() + b"\0" + raw_commit))
        commit_out = MOD.compare_commit_pairs(sparse, None, {
            "corrupt": (fx.old, fx.new), "intact": (fx.new, fx.new)})
        self.assertIsNone(commit_out["corrupt"].paths)
        self.assert_vector(commit_out["intact"], ())
        EVIDENCE["corrupt_native_object_rejected"] = True

    def test_explicit_fetch_batch_dedup_and_partial_failure(self):
        fx = self.fx
        uri = fx.repo.resolve().as_uri()
        solo = fx.new_repo(self.parent, "one.git")
        many = fx.new_repo(self.parent, "many.git")
        one_stats, many_stats = {}, {}
        one = MOD.compare_tree_pairs(solo, uri, {"one": (fx.old_tree, fx.new_tree)},
                                     batch_size=64, stats=one_stats)
        self.assert_vector(one["one"])
        duplicates = {str(i): (fx.old_tree, fx.new_tree) for i in range(20)}
        dup = MOD.compare_tree_pairs(many, uri, duplicates, batch_size=64, stats=many_stats)
        for result in dup.values():
            self.assert_vector(result)
        self.assertEqual(one_stats["unique_fetch_wants"], many_stats["unique_fetch_wants"])
        self.assertEqual(one_stats["fetch_batches"], many_stats["fetch_batches"])
        self.assertGreater(one_stats["fetch_batches"], 0)
        self.assertFalse(present(many, fx.old_blob))
        self.assertFalse(present(many, fx.untouched))
        partial = fx.new_repo(self.parent, "partial.git")
        partial_stats = {}
        results = MOD.compare_tree_pairs(partial, uri, {
            "valid": (fx.old_tree, fx.new_tree), "missing": (fx.old_tree, "12" * 20)},
            stats=partial_stats, batch_size=64)
        self.assert_vector(results["valid"])
        self.assertIsNone(results["missing"].paths)
        self.assertGreater(partial_stats["fetch_batches"], one_stats["fetch_batches"])
        for repo in (solo, many, partial):
            self.assertEqual(git(repo, "for-each-ref", "--format=%(refname)").stdout, b"")
            self.assertFalse((repo / "FETCH_HEAD").exists())
            self.assertFalse((repo / "shallow").exists())
        EVIDENCE["fetch_statistics"] = {"single": one_stats, "20_aliases": many_stats,
                                       "partial_failure": partial_stats}

    def test_headers_alternate_and_view_object_persistence(self):
        fx = self.fx
        headers = fx.new_repo(self.parent, "headers.git")
        view = fx.new_repo(self.parent, "view.git")
        copy_objects(fx.repo, headers, {fx.old, fx.new})
        alternate = view / "objects" / "info" / "alternates"
        alternate.write_bytes(((headers / "objects").resolve().as_posix() + "\n").encode("utf-8"))
        before = sorted(str(p.relative_to(headers / "objects")) for p in (headers / "objects").rglob("*"))
        stats = {}
        result = MOD.compare_commit_pairs(view, fx.repo.resolve().as_uri(),
                                          {"view": (fx.old, fx.new)}, stats=stats)
        self.assert_vector(result["view"])
        self.assertEqual(before, sorted(str(p.relative_to(headers / "objects"))
                                       for p in (headers / "objects").rglob("*")))
        self.assertTrue(present(view, fx.new_tree))
        self.assertFalse(present(headers, fx.new_tree))
        self.assertFalse((view / "shallow").exists())
        self.assertFalse((view / "FETCH_HEAD").exists())
        self.assertEqual(git(view, "for-each-ref", "--format=%(refname)").stdout, b"")
        repeated = {}
        again = MOD.compare_commit_pairs(view, None, {"again": (fx.old, fx.new)}, stats=repeated)
        self.assert_vector(again["again"])
        self.assertEqual(repeated.get("fetch_batches", 0), 0)
        EVIDENCE["alternate_view_resume"] = True

    def test_deadline_preserves_completed_records(self):
        fx = self.fx
        stats = {}
        original = MOD._Objects.checkpoint

        def expire_after_empty_tree(db):
            if db.stats.get("hashed_trees", 0):
                db.deadline = 0
            original(db)

        with patch.object(MOD._Objects, "checkpoint", expire_after_empty_tree):
            out = MOD.compare_tree_pairs(fx.repo, None, {
                "complete": (fx.empty, fx.empty), "pending": (fx.old_tree, fx.new_tree)},
                stats=stats, deadline=time.monotonic() + 60)
        self.assert_vector(out["complete"], ())
        self.assertIsNone(out["pending"].paths)
        self.assertIn("deadline", out["pending"].errors[0])
        self.assertEqual(stats["deadline_reached"], 1)
        expired = MOD.compare_tree_pairs(fx.repo, None, {"expired": (fx.empty, fx.empty)},
                                         deadline=time.monotonic() - 1)
        self.assertIsNone(expired["expired"].paths)
        EVIDENCE["deadline_keeps_complete_records"] = True

    def test_native_fetch_timeout(self):
        fx = self.fx
        target = fx.new_repo(self.parent, "slow.git")
        original = MOD._Objects.run
        slow = slow_git_args()

        def stall_fetch(db, args, stdin=None, timeout=None):
            return original(db, slow if args[0] == "fetch" else args, stdin, timeout)

        start = time.monotonic()
        with patch.object(MOD._Objects, "run", stall_fetch):
            out = MOD.compare_tree_pairs(target, "fixture://slow", {
                "slow": (fx.old_tree, fx.new_tree)}, deadline=start + 0.5)
        self.assertLess(time.monotonic() - start, 10)
        self.assertIsNone(out["slow"].paths)
        self.assertIn("deadline", out["slow"].errors[0])
        EVIDENCE["native_fetch_timeout"] = True

    def test_fetch_operation_timeout_preserves_independent_records(self):
        fx = self.fx
        target = fx.new_repo(self.parent, "fetch-timeout.git")
        copy_objects(fx.repo, target, fx.trees)
        original = MOD._Objects.run
        slow = slow_git_args()

        def stall_fetch(db, args, stdin=None, timeout=None):
            return original(db, slow if args[0] == "fetch" else args, stdin, timeout)

        stats = {}
        start = time.monotonic()
        with patch.object(MOD._Objects, "run", stall_fetch):
            out = MOD.compare_tree_pairs(target, "fixture://slow", {
                "good": (fx.old_tree, fx.new_tree), "hung": (fx.old_tree, "12" * 20)},
                stats=stats, deadline=start + 15, fetch_timeout=0.25)
        self.assertLess(time.monotonic() - start, 10)
        self.assert_vector(out["good"])
        self.assertIsNone(out["hung"].paths)
        self.assertGreaterEqual(stats["fetch_timeouts"], 1)
        self.assertEqual(stats.get("deadline_reached", 0), 0)
        EVIDENCE["fetch_operation_timeout_isolated"] = True

    def test_object_read_timeout_preserves_independent_records(self):
        fx = self.fx
        original = MOD._Objects.run
        slow = slow_git_args()

        def stall_body(db, args, stdin=None, timeout=None):
            if args == ["cat-file", "--batch"] and stdin == fx.old_tree.encode() + b"\n":
                return original(db, slow, stdin, timeout)
            return original(db, args, stdin, timeout)

        stats = {}
        start = time.monotonic()
        with patch.object(MOD._Objects, "run", stall_body):
            out = MOD.compare_tree_pairs(fx.repo, None, {
                "before": (fx.empty, fx.empty), "hung": (fx.old_tree, fx.new_tree),
                "after": (fx.new_tree, fx.new_tree)},
                stats=stats, deadline=start + 15, read_timeout=0.5)
        self.assertLess(time.monotonic() - start, 10)
        self.assert_vector(out["before"], ())
        self.assert_vector(out["after"], ())
        self.assertIsNone(out["hung"].paths)
        self.assertTrue(any("exceeded" in message for message in out["hung"].errors))
        self.assertGreaterEqual(stats["operation_timeouts"], 1)
        self.assertEqual(stats.get("deadline_reached", 0), 0)
        EVIDENCE["object_read_operation_timeout_isolated"] = True

    def test_public_process_runner_byte_result(self):
        command = [sys.executable, "-c",
                   "import sys; data = sys.stdin.buffer.read(); "
                   "sys.stdout.buffer.write(data + bytes([0, 255])); "
                   "sys.stderr.buffer.write(b'expected-error'); sys.exit(7)"]
        completed = MOD.run_process(command, input=b"payload", timeout=10, env=ENV)
        self.assertEqual(completed.returncode, 7)
        self.assertEqual(completed.stdout, b"payload\0\xff")
        self.assertEqual(completed.stderr, b"expected-error")
        EVIDENCE["public_runner_byte_capture"] = True

    def test_seeded_native_tree_matrix(self):
        fx = self.fx
        rng = random.Random(251)
        leaf_modes = (b"100644", b"100755", b"120000", b"160000")
        ordinary = (fx.old_blob, fx.new_blob, fx.same_blob)
        names = (b"a", b"a.", b"b", b"byte-\xff", b"space name")

        def generate(depth):
            entries = {}
            for name in names:
                if rng.randrange(4) == 0:
                    continue
                if depth and rng.randrange(3) == 0:
                    entries[name] = (b"40000", generate(depth - 1))
                else:
                    mode = rng.choice(leaf_modes)
                    oid = rng.choice((fx.sub_old, fx.sub_new) if mode == b"160000" else ordinary)
                    entries[name] = (mode, oid)
            return tree(fx.repo, entries)

        pairs = {str(i): (generate(2), generate(2)) for i in range(24)}
        expected = {key: raw_paths(fx.repo, *pair) for key, pair in pairs.items()}
        out = MOD.compare_tree_pairs(fx.repo, None, pairs, cache_bytes=4096, batch_size=7)
        for key in pairs:
            self.assert_vector(out[key], expected[key])
        EVIDENCE["seeded_native_tree_pairs"] = len(pairs)

    def test_cache_eviction_and_sha256_storage(self):
        fx = self.fx
        result = MOD.compare_tree_pairs(fx.repo, None, {"nocache": (fx.old_tree, fx.new_tree)},
                                       cache_bytes=0, batch_size=1)
        self.assert_vector(result["nocache"])
        parent = self.parent / "sha256"
        parent.mkdir()
        try:
            other = Fixture(parent, "sha256")
        except unittest.SkipTest:
            EVIDENCE["sha256_storage"] = "unsupported by installed native Git"
            return
        result = MOD.compare_commit_pairs(other.repo, None, {"sha256": (other.old, other.new)})
        self.assert_vector(result["sha256"], other.expected)
        EVIDENCE["sha256_storage"] = True


def main():
    global MOD, SOURCE
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    args = parser.parse_args()
    SOURCE = args.source.resolve()
    raw = SOURCE.read_bytes()
    spec = importlib.util.spec_from_file_location("merkle_paths_under_test", SOURCE)
    MOD = importlib.util.module_from_spec(spec)
    # dataclasses resolves module annotations through sys.modules.
    sys.modules[spec.name] = MOD
    spec.loader.exec_module(MOD)
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(MerkleFixtures)
    result = unittest.TextTestRunner(verbosity=2, stream=sys.stderr).run(suite)
    receipt = {
        "schema": 1,
        "source_sha256": hashlib.sha256(raw).hexdigest(),
        "source_bytes": len(raw),
        "git_version": subprocess.check_output(["git", "--version"], env=ENV).decode().strip(),
        "tests_run": result.testsRun,
        "failures": len(result.failures),
        "errors": len(result.errors),
        "skipped": [reason for _, reason in result.skipped],
        "success": result.wasSuccessful(),
        "evidence": EVIDENCE,
    }
    print(json.dumps(receipt, ensure_ascii=True, sort_keys=True, indent=2))
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
