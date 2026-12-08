"""Regression checks for support masks and edge-preservation witnesses."""
import copy
import json
from pathlib import Path
import unittest

import verify


class DonorChecks(unittest.TestCase):
    def setUp(self):
        self.graph = verify.vega_edges()
        self.row = json.loads(Path(__file__).with_name("maps.json").read_bytes())["maps"][0]

    def test_lost_edge(self):
        bad = copy.deepcopy(self.row)
        bad["image"][3] = bad["image"][0]
        with self.assertRaisesRegex(ValueError, "lost"):
            verify.check_map(bad, self.graph)

    def test_missing_vertex(self):
        bad = copy.deepcopy(self.row)
        bad["image"][0] = None
        with self.assertRaisesRegex(ValueError, "active vertex mismatch"):
            verify.check_map(bad, self.graph)

    def test_donor_cores_and_retraction(self):
        self.assertTrue(verify.hom_exists(16383, 16383, self.graph))
        self.assertTrue(verify.hom_exists(57343, 24575, self.graph))
        self.assertFalse(verify.hom_exists(16383, 24575, self.graph))
        self.assertFalse(verify.hom_exists(24575, 16383, self.graph))


if __name__ == "__main__":
    unittest.main()
