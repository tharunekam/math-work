"""Read entire stock Lean axiom reports, including wrapped dependency lists."""
import re

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REQUEST = re.compile(r"^\s*#print\s+axioms\s+([^\s]+)", re.MULTILINE)
HEADER = re.compile(r"^'(.+)' (depends on axioms:|does not depend on any axioms)", re.MULTILINE)
DEPENDENCIES = re.compile(r"\s*\[([^\[\]]*)\]")

def field_axiom_reports(source, output):
    requests = REQUEST.findall(source)
    reports = list(HEADER.finditer(output))
    if len(requests) != len(reports):
        raise ValueError(f"requested {len(requests)} axiom reports, received {len(reports)}")
    for expected, report in zip(requests, reports):
        actual = report.group(1)
        expected = expected.removeprefix("_root_.")
        if actual != expected and not actual.endswith("." + expected):
            raise ValueError(f"axiom report for {actual}, expected {expected}")
        if report.group(2) == "depends on axioms:":
            body = DEPENDENCIES.match(output, report.end())
            if body is None:
                raise ValueError(f"incomplete axiom report for {actual}")
            terms = [part.strip() for part in body.group(1).split(",")]
            if any(term not in ALLOWED for term in terms):
                raise ValueError(f"unapproved axiom in {actual}: {terms}")
    return len(reports)
