"""Regression tests for complete GitHub file connections and ambiguous deltas."""
import importlib.util
from pathlib import Path
import sqlite3
import unittest

spec = importlib.util.spec_from_file_location("inventory", Path(__file__).with_name("index.py"))
inventory = importlib.util.module_from_spec(spec)
spec.loader.exec_module(inventory)


class FilePaths(unittest.TestCase):
    def test_single_file(self):
        row = {"path": "proofs/a.lean", "changeType": "ADDED"}
        data = {"nodes": [row], "totalCount": 1, "pageInfo": {"hasNextPage": False}}
        self.assertEqual(inventory.checked_paths(data), {"proofs/a.lean"})

    def test_empty_page_requires_tree_equality(self):
        data = {"nodes": [], "totalCount": 0, "pageInfo": {"hasNextPage": False}}
        self.assertIsNone(inventory.checked_paths(data))

    def test_retry_only_exact_empty_versions_in_restored_copy(self):
        db = sqlite3.connect(":memory:")
        self.addCleanup(db.close)
        db.execute("CREATE TABLE files_v1(pr, base, head, paths)")
        db.execute("CREATE TABLE receipts_v1(pr, base, head, method)")
        versions = [(1, "base", "old"), (1, "base", "new"), (2, "base", "old")]
        for key, files in zip(versions, ["[]", '["proofs/a.lean"]', '["proofs/b.lean"]']):
            db.execute("INSERT INTO files_v1 VALUES(?,?,?,?)", (*key, files))
            db.execute("INSERT INTO receipts_v1 VALUES(?,?,?,?)", (*key, "github-file-connection"))
        inventory.discard_cached_empty_paths(db)
        inventory.discard_cached_empty_paths(db)
        for table in ("files_v1", "receipts_v1"):
            self.assertEqual(db.execute(f"SELECT pr,base,head FROM {table} ORDER BY pr").fetchall(),
                             versions[1:])

    def test_ambiguous_and_incomplete_connections(self):
        row = {"path": "proofs/a.lean", "changeType": "ADDED"}
        base = {"nodes": [row], "totalCount": 1, "pageInfo": {"hasNextPage": False}}
        for data in (None, {}, {**base, "pageInfo": {"hasNextPage": True}},
                     {**base, "totalCount": 2}, {**base, "nodes": [None]},
                     {**base, "nodes": [dict(row, changeType="RENAMED")]},
                     {**base, "nodes": [row, row], "totalCount": 2}):
            self.assertIsNone(inventory.checked_paths(data))


if __name__ == "__main__":
    unittest.main()
