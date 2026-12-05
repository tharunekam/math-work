"""Check the claimed Boolean models for each omitted vertex or pair of vertices."""
from itertools import combinations
import json
from pathlib import Path

from geometric_cnf import instance


def main():
    variables, clauses = instance()
    models = json.loads(Path(__file__).with_name("vertex-deletion-models.json").read_text())
    outside = (0, 1, 2, 13, 14, 15)
    cases = [(vertex,) for vertex in range(16)] + list(combinations(outside, 2))
    expected = {"-".join(map(str, case)) for case in cases}
    if set(models) != expected:
        raise ValueError("model list differs from the 31 expected deletion cases")
    supports = [set()]
    for variable in variables:
        supports.append(set(variable[1:] if variable[0] == "color" else variable[2:]))
    for case in cases:
        key = "-".join(map(str, case))
        assignment = int(models[key], 16)
        if not 0 <= assignment < 1 << len(variables):
            raise ValueError(f"invalid assignment for {key}")
        removed = set(case)
        for clause_id, (_, clause) in enumerate(clauses, 1):
            if any(supports[abs(lit)] & removed for lit in clause):
                continue
            if not any(bool((assignment >> (abs(lit)-1)) & 1) == (lit>0) for lit in clause):
                raise ValueError(f"deletion {key} fails clause {clause_id}")
    print(f"Verified all retained clauses in {len(cases)} vertex-deletion models.")


if __name__ == "__main__":
    main()
