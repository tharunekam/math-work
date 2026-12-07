"""Regression cases from wrapped stock Lean output, including a trailing unapproved axiom."""
import unittest
from field_axiom_reports import field_axiom_reports

class FieldAxiomAudit(unittest.TestCase):
    source = "#print axioms Foo.t\n#print axioms Foo.u\n"
    log = "'Foo.t' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n'Foo.u' does not depend on any axioms\n"

    def test_wrapped_and_empty(self):
        self.assertEqual(field_axiom_reports(self.source, self.log), 2)

    def test_last_line_is_audited(self):
        with self.assertRaises(ValueError):
            field_axiom_reports(self.source, self.log.replace("Quot.sound", "Foo.unsound"))

    def test_missing_or_incorrect_report(self):
        for edited in (self.log.replace("]", ""), self.log.replace("'Foo.u'", "'Foo.z'"), self.log.split("'Foo.u'")[0]):
            with self.assertRaises(ValueError):
                field_axiom_reports(self.source, edited)

if __name__ == "__main__":
    unittest.main()
