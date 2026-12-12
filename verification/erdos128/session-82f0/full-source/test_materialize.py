#!/usr/bin/env python3
"""Bounded transport tests. These never write Git objects or run Lean."""
import copy
import hashlib
import io
import json
from pathlib import Path
import sys
import tarfile
import unittest

sys.dont_write_bytecode = True
import materialize as m


SOURCE = b"theorem transport_fixture : True := True.intro\n"
PATH = m.PREFIX + "Cell0000.lean"
ENTRY = {"path": PATH, "kind": "leaf", "leaf_index": 0,
         "module": m.MODULE_PREFIX + "Cell0000", "bytes": len(SOURCE),
         "sha256": hashlib.sha256(SOURCE).hexdigest(),
         "git_blob_sha1": m.git_hash("blob", SOURCE)}


def archive(items):
    target = io.BytesIO()
    with tarfile.open(fileobj=target, mode="w:gz") as stream:
        for name, data, changes in items:
            info = tarfile.TarInfo(name)
            info.size, info.mode = len(data), 0o644
            for key, value in changes.items():
                setattr(info, key, value)
            stream.addfile(info, io.BytesIO(data))
    return target.getvalue()


class ReadOnlyTrees:
    def __init__(self, root):
        self.objects = {}
        self.root = self.add(root)

    def add(self, entries):
        raw = m.serialize_tree(entries)
        oid = m.git_hash("tree", raw)
        self.objects[oid] = raw
        return oid

    def object(self, kind, oid):
        assert kind == "tree"
        return self.objects[oid]


class TransportTests(unittest.TestCase):
    def test_exact_regular_source(self):
        self.assertEqual(list(m.archive_members(archive([(PATH, SOURCE, {})]), {PATH: ENTRY})), [(PATH, SOURCE)])
        self.assertEqual(m.classify_entry(ENTRY), ("leaf", 0))

    def test_missing_source(self):
        with self.assertRaises(ValueError):
            list(m.archive_members(archive([]), {PATH: ENTRY}))

    def test_duplicate_source(self):
        with self.assertRaises(ValueError):
            list(m.archive_members(archive([(PATH, SOURCE, {})] * 2), {PATH: ENTRY}))

    def test_extra_source(self):
        with self.assertRaises(ValueError):
            list(m.archive_members(archive([(PATH + "x", SOURCE, {})]), {PATH: ENTRY}))

    def test_changed_source_bytes(self):
        with self.assertRaises(ValueError):
            list(m.archive_members(archive([(PATH, SOURCE[:-1] + b" ", {})]), {PATH: ENTRY}))

    def test_changed_declared_size(self):
        bad = dict(ENTRY, bytes=ENTRY["bytes"] + 1)
        with self.assertRaises(ValueError):
            list(m.archive_members(archive([(PATH, SOURCE, {})]), {PATH: bad}))

    def test_symlink(self):
        with self.assertRaises(ValueError):
            list(m.archive_members(archive([(PATH, SOURCE, {"type": tarfile.SYMTYPE, "linkname": "elsewhere"})]), {PATH: ENTRY}))

    def test_executable_mode(self):
        with self.assertRaises(ValueError):
            list(m.archive_members(archive([(PATH, SOURCE, {"mode": 0o755})]), {PATH: ENTRY}))

    def test_changed_owner_or_time(self):
        for changes in ({"uid": 1}, {"mtime": 1}, {"uname": "other"}):
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                list(m.archive_members(archive([(PATH, SOURCE, changes)]), {PATH: ENTRY}))

    def test_noncanonical_paths(self):
        for path in ("../escape", "/absolute", "a/../b", "a//b", "a/./b", "a\\b", "a:b"):
            with self.subTest(path=path), self.assertRaises(ValueError):
                m.safe_path(path)

    def test_outside_exact_namespace(self):
        for path in ("lemmas/Unrelated.lean", m.PREFIX + "Result.lean", m.PREFIX + "Cell1694.lean", m.PREFIX + "Branches/Group055.lean"):
            bad = dict(ENTRY, path=path)
            with self.subTest(path=path), self.assertRaises(ValueError):
                m.classify_entry(bad)

    def test_wrong_module_or_leaf_identity(self):
        for changes in ({"module": "E128Expected82f0"}, {"leaf_index": 1}, {"kind": "assembly"}):
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                m.classify_entry(dict(ENTRY, **changes))

    def test_preserves_unrelated_base_modes_and_objects(self):
        old, new = "11" * 20, "22" * 20
        git = ReadOnlyTrees({b"keep": (b"100755", old), b"link": (b"120000", old), b"submodule": (b"160000", old)})
        tree, created, existing = m.overlay(git, git.root, {"new/leaf.lean": new})
        self.assertFalse(existing)
        root = m.parse_tree(next(x["bytes"] for x in created if x["sha"] == tree))
        self.assertEqual(root[b"keep"], (b"100755", old))
        self.assertEqual(root[b"link"], (b"120000", old))
        self.assertEqual(root[b"submodule"], (b"160000", old))

    def test_preserves_existing_identical_source(self):
        old = "11" * 20
        git = ReadOnlyTrees({b"file.lean": (b"100644", old)})
        tree, _, existing = m.overlay(git, git.root, {"file.lean": old})
        self.assertEqual(tree, git.root)
        self.assertEqual(existing, [{"path": "file.lean", "git_blob": old}])

    def test_rejects_existing_source_replacement(self):
        for mode, old, new in ((b"100644", "11" * 20, "22" * 20), (b"100755", "11" * 20, "11" * 20)):
            git = ReadOnlyTrees({b"file.lean": (mode, old)})
            with self.subTest(mode=mode), self.assertRaises(ValueError):
                m.overlay(git, git.root, {"file.lean": new})

    def test_rejects_overlay_through_link(self):
        git = ReadOnlyTrees({b"dir": (b"120000", "11" * 20)})
        with self.assertRaises(ValueError):
            m.overlay(git, git.root, {"dir/file.lean": "22" * 20})

    def test_git_tree_directory_sorting(self):
        oid = "11" * 20
        entries = {b"a": (b"40000", oid), b"a.c": (b"100644", oid), b"b": (b"100644", oid)}
        raw = m.serialize_tree(entries)
        self.assertLess(raw.index(b"a.c\0"), raw.index(b"a\0"))
        self.assertEqual(m.parse_tree(raw), entries)
        with self.assertRaises(ValueError):
            m.parse_tree(raw + b"100644 b\0" + bytes.fromhex(oid))

    def test_payload_binding(self):
        expected = m.binding(SOURCE)
        m.require_binding(SOURCE, expected)
        for key, value in (("bytes", 0), ("sha256", "0" * 64), ("git_blob", "0" * 40)):
            with self.subTest(key=key), self.assertRaises(ValueError):
                m.require_binding(SOURCE, dict(expected, **{key: value}))


if __name__ == "__main__":
    unittest.main(verbosity=2)
