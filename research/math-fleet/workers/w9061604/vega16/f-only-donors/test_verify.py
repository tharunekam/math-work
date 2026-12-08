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

    def test_incorrect_core_image(self):
        bad = copy.deepcopy(self.row)
        bad["core_image"].pop()
        with self.assertRaisesRegex(ValueError, "incorrect core image"):
            verify.check_map(bad, self.graph)

    def test_lean_tables_match_certificate(self):
        directory = Path(__file__).parent
        packet = json.loads((directory / "maps.json").read_bytes())
        lean = (directory / "VegaDonors.lean").read_text()
        rows = packet["maps"]
        domains = sorted({(row["target"], tuple(row["core_image"])) for row in rows})

        def array(name):
            marker = f"private def {name} : "
            source = lean.split(marker, 1)[1].split(" := ", 1)[1].split("\n\n", 1)[0]
            return json.loads(source.replace("#[", "["))

        self.assertEqual(array("masks"), [row["source"] for row in rows])
        self.assertEqual(array("heavyMasks"), [sum(1 << v for v in vs) for _, vs in domains])
        occupied = []
        for domain in domains:
            row = next(r for r in rows if (r["target"], tuple(r["core_image"])) == domain)
            active = {13 if v == 14 else v for v in row["image"] if v is not None}
            occupied.append(sum(1 << v for v in active))
        self.assertEqual(array("occupiedMasks"), occupied)
        expected_domains = [domains.index((row["target"], tuple(row["core_image"]))) for row in rows]
        self.assertEqual(array("domains"), expected_domains)
        expected_images = [
            [0 if v is None else 13 if v == 14 else v for v in row["image"]]
            for row in rows
        ]
        self.assertEqual(array("images"), expected_images)

    def test_donor_cores_and_retraction(self):
        self.assertTrue(verify.hom_exists(16383, 16383, self.graph))
        self.assertTrue(verify.hom_exists(57343, 24575, self.graph))
        self.assertFalse(verify.hom_exists(16383, 24575, self.graph))
        self.assertFalse(verify.hom_exists(24575, 16383, self.graph))


if __name__ == "__main__":
    unittest.main()
