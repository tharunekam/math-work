"""Regression tests for complete GitHub file connections and ambiguous deltas."""
import importlib.util
from pathlib import Path
import unittest

spec = importlib.util.spec_from_file_location("inventory", Path(__file__).with_name("index.py"))
inventory = importlib.util.module_from_spec(spec)
spec.loader.exec_module(inventory)


class FilePaths(unittest.TestCase):
    def test_single_file_and_empty_diffs(self):
        for nodes in ([], [{"path": "proofs/a.lean", "changeType": "ADDED"}]):
            data = {"nodes": nodes, "totalCount": len(nodes), "pageInfo": {"hasNextPage": False}}
            self.assertEqual(inventory.checked_paths(data), {r["path"] for r in nodes})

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
