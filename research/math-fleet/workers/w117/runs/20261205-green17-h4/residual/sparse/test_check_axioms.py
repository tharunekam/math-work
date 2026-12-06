import unittest
from check_axioms import check

class AxiomReports(unittest.TestCase):
    def test_wrapped_actual_output(self):
        text = "'Green17Bridge.Historical.ComposedV2.unsat_of_explicit_remaining' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
        self.assertEqual(check(text, 'unsat_of_explicit_remaining'), {'propext','Classical.choice','Quot.sound'})
    def test_single_line(self):
        self.assertEqual(check("'A.x' depends on axioms: [propext]\n", 'x'), {'propext'})
    def test_none(self):
        self.assertEqual(check("'A.x' does not depend on any axioms\n", 'x'), set())
    def test_reject(self):
        bad = ["'A.x' depends on axioms: [propext,\n sorryAx]\n", "'A.x' depends on axioms: [propext,\n Classical.choice", "'A.x' depends on axioms: [propext] junk\n", "'A.x' depends on axioms: [propext,]\n", "'A.x' depends on axioms: [propext,propext]\n", "'A.x' does not depend on any axioms\n'A.x' depends on axioms: [sorryAx]\n", "'A.y' depends on axioms: [propext]\n", "'A.x' depends on axioms: [propext,\n A.custom]\n"]
        for s in bad:
            with self.subTest(s=s), self.assertRaises(ValueError):
                check(s,'x')

if __name__ == '__main__': unittest.main()
