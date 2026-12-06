"""Require exactly one explicit #print axioms report; allow only standard axioms.

Lean pretty-prints long axiom lists over multiple lines. Do not accept a
truncated list, trailing material, duplicate reports, or unknown axioms.
"""
import re
import sys
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(report, name):
    # Identify complete report names separately, even if the body is malformed.
    headers = [m for m in re.finditer(r"(?m)^'([^'\n]+)'[ \t]+", report)
               if m.group(1).rsplit(".", 1)[-1] == name]
    if len(headers) != 1:
        raise ValueError(f"expected one axiom report for {name}: {len(headers)}")
    start = headers[0].end()
    body = report[start:]
    if re.match(r"does not depend on any axioms[ \t]*(?:\r?\n|\Z)", body):
        return set()
    match = re.match(r"depends on axioms:[ \t]*\[([A-Za-z0-9_.,\s]*)\][ \t]*(?:\r?\n|\Z)", body)
    if match is None:
        raise ValueError(f"unexpected or truncated axiom report for {name}")
    values = [a.strip() for a in match.group(1).split(",")]
    if not all(values) or len(set(values)) != len(values):
        raise ValueError(f"malformed axiom list: {values}")
    used = set(values)
    if used - ALLOWED:
        raise ValueError(f"unapproved axiom: {used - ALLOWED}")
    return used


if __name__ == "__main__":
    check(Path(sys.argv[1]).read_text(), sys.argv[2])
