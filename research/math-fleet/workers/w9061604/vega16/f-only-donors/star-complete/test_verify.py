import json
from pathlib import Path
import unittest
import verify


class ProofTests(unittest.TestCase):
    def setUp(self):
        self.packet = json.loads(Path(__file__).with_name("certificate.json").read_bytes())

    def test_negative_product(self):
        self.packet["tree"][3][1][0][0][2] = "-1"
        with self.assertRaisesRegex(ValueError,"nonnegative-product"):
            verify.verify(self.packet)

    def test_missing_mass(self):
        self.packet["tree"][4][1][1][0][2] = "1"
        with self.assertRaisesRegex(ValueError,"mixture mass"):
            verify.verify(self.packet)

    def test_distinct_witness_energies(self):
        self.assertNotEqual(verify.witness_energy(3, 2),verify.witness_energy(5, 1))

if __name__=="__main__":
    unittest.main()
