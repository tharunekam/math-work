"""Regression checks for frozen coverage, resume validation and concurrent worker writes."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import endpoint_frontier as ep


class CoverageTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.temp = tempfile.TemporaryDirectory()
        cls.directory = Path(cls.temp.name)
        ep.load_inputs(cls.directory)
        cls.base = ep.read_base(cls.directory, 8)

    @classmethod
    def tearDownClass(cls):
        cls.temp.cleanup()

    def test_partition_and_lost_or_foreign_paths(self):
        for cell in ep.CELLS:
            base = ep.read_base(self.directory, cell)
            roots = [path for s in ep.SHARDS for path in ep.blank(base, s)["pending"]]
            self.assertEqual(len(roots), len(set(roots)))
            self.assertEqual(set(roots), set(base["pending"]))
        d = ep.blank(self.base, 1)
        p = d["pending"].pop(0)
        with self.assertRaises(ValueError):
            ep.validate_partition(self.base, d, 1)
        d["nodes"][p] = {"kind": "split", "mask": 1}
        d["pending"].extend([p + "0", p + "1"])
        ep.validate_partition(self.base, d, 1)
        with self.assertRaises(ValueError):
            ep.validate_partition(self.base, d, 0)
        d["pending"].pop()
        with self.assertRaises(ValueError):
            ep.validate_partition(self.base, d, 1)

    def test_false_certificate_is_rejected(self):
        d = ep.blank(self.base, 0)
        p = d["pending"].pop(0)
        d["nodes"][p] = {"kind": "empty", "dual": []}
        with self.assertRaises(AssertionError):
            ep.replay(self.base, {0: d}, self.directory)

    def test_other_shards_remain_in_global_replay(self):
        d = ep.blank(self.base, 0)
        p = d["pending"].pop(0)
        d["nodes"][p] = {"kind": "split", "mask": 1}
        d["pending"].extend([p + "0", p + "1"])
        report = ep.replay(self.base, {0: d}, self.directory)
        self.assertEqual(report["open_leaves"], len(self.base["pending"]) + 1)
        self.assertFalse(report["whole_cell"])


class PublicationTests(unittest.TestCase):
    def test_unrelated_writes_preserved_and_same_shard_conflict_rejected(self):
        with tempfile.TemporaryDirectory() as t:
            temp = Path(t)
            original = Path.cwd()
            subprocess.run(["git", "init", "-q", "--bare", str(temp / "remote")], check=True)
            subprocess.run(["git", "init", "-q", str(temp / "writer")], check=True)
            try:
                os.chdir(temp / "writer")
                ep.git("config", "user.name", "Test")
                ep.git("config", "user.email", "test@example.invalid")
                ep.git("remote", "add", "origin", temp / "remote")
                ep.git("commit", "-qm", "test base", "--allow-empty")
                ep.git("push", "-q", "origin", f"HEAD:{ep.WORKER_REF}")
                path = ep.state_file(4, 0)
                other = ep.state_file(4, 1)
                a = ep.publish(path, b"first", None, 4, 0, 1)
                ep.publish(other, b"sibling", None, 4, 1, 1)
                b = ep.publish(path, b"second", a, 4, 0, 2)
                self.assertEqual(b, ep.publish(path, b"second", a, 4, 0, 2))
                head = ep.remote_head()
                self.assertEqual(ep.load_at(head, path), b"second")
                self.assertEqual(ep.load_at(head, other), b"sibling")
                with self.assertRaises(ValueError):
                    ep.publish(path, b"stale", a, 4, 0, 2)
            finally:
                os.chdir(original)


if __name__ == "__main__":
    unittest.main()
