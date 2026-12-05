"""Generate six-point clauses under the actual W241 units and their positive RUP hints."""
import argparse
from collections import defaultdict
from functools import cache
from itertools import combinations, product
from pathlib import Path
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cert"))
from geometric_cnf import instance
from patterns import patterns


def candidates():
    variables, rows = instance()
    triple_id = {v[1:]: i for i, v in enumerate(variables, 1) if v[0] == "color"}
    fixed = {clause[0] for rule, clause in rows if rule[0] == "unit"}
    allowed_patterns, _ = patterns()
    columns = [sum(1 << i for i, p in enumerate(allowed_patterns) if (p >> j) & 1)
               for j in range(20)]
    universe = (1 << len(allowed_patterns)) - 1
    found = {}
    for subset in combinations(range(16), 6):
        variables = [triple_id[t] for t in combinations(subset, 3)]
        remaining = universe
        for variable, column in zip(variables, columns):
            if variable in fixed:
                remaining &= column
            if -variable in fixed:
                remaining &= ~column
        if remaining == universe:
            continue
        assert remaining
        support = [(column & remaining, remaining & ~column) for column in columns]
        free = []
        for i, variable in enumerate(variables):
            positive, negative = support[i]
            if positive and negative:
                free.append(i)
                continue
            literal = variable if positive else -variable
            if literal not in fixed:
                found.setdefault((literal,), subset)
        for i, j in combinations(free, 2):
            for first, second in product(range(2), repeat=2):
                if support[i][first] & support[j][second]:
                    continue
                a = variables[i] if first else -variables[i]
                b = variables[j] if second else -variables[j]
                found.setdefault((a, b), subset)
    return found


def propagate(clause, source):
    """Refute the negated clause, then retain only the conflict's antecedents."""
    values = {abs(lit): (lit < 0, None) for lit in clause}
    dependencies = {}
    order = []
    conflict = None
    while conflict is None:
        before = len(values)
        for row_id, row in source:
            open_literals = []
            parents = []
            for lit in row:
                known = values.get(abs(lit))
                if known is None:
                    open_literals.append(lit)
                elif known[0] == (lit > 0):
                    break
                elif known[1] is not None:
                    parents.append(known[1])
            else:
                if len(open_literals) > 1:
                    continue
                order.append(row_id)
                dependencies[row_id] = parents
                if not open_literals:
                    conflict = row_id
                    break
                lit = open_literals[0]
                values[abs(lit)] = (lit > 0, row_id)
        if before == len(values):
            break
    if conflict is None:
        return None
    needed = set()
    pending = [conflict]
    while pending:
        row_id = pending.pop()
        if row_id not in needed:
            needed.add(row_id)
            pending.extend(dependencies[row_id])
    return [row_id for row_id in order if row_id in needed]


def local_rup(variables, rows, found):
    masks = [0] + [sum(1 << i for i in (key[1:] if key[0] == "color" else key[2:]))
                   for key in variables]
    by_scope = defaultdict(list)
    for row_id, (_, clause) in enumerate(rows, 1):
        mask = 0
        for lit in clause:
            mask |= masks[abs(lit)]
        by_scope[mask].append((row_id, clause))

    @cache
    def source_for(subset):
        mask = sum(1 << i for i in subset)
        current = mask
        result = []
        while current:
            result.extend(by_scope.get(current, ()))
            current = (current - 1) & mask
        return result

    recorded, missing = {}, {}
    for clause, subset in sorted(found.items(), key=lambda item: (len(item[0]), item[0])):
        hints = propagate(clause, source_for(subset))
        if hints is None:
            missing[clause] = subset
        else:
            recorded[clause] = hints
    return recorded, missing


def conflicts(solver, original, extra):
    clauses = [row for _, row in original] + list(extra)
    input_data = f"p cnf 1040 {len(clauses)}\n" + "".join(
        " ".join(map(str, row)) + " 0\n" for row in clauses)
    result = subprocess.run([solver, "--plain", "--stabilizeonly", "--no-chrono"],
                            input=input_data.encode(), capture_output=True, timeout=300)
    if result.returncode != 20:
        raise ValueError("expected an UNSAT result")
    return int(re.search(rb"^c conflicts:\s+(\d+)", result.stdout, re.M)[1])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solver")
    args = parser.parse_args()
    variables, rows = instance()
    checked, missing = local_rup(variables, rows, candidates())
    if missing:
        raise ValueError("some proposed clauses lack local RUP proofs")
    versions = {"original": [], "all": list(checked),
                "units": [c for c in checked if len(c) == 1],
                "at_least_four_hints": [c for c, h in checked.items() if len(h) >= 4],
                "under_four_hints": [c for c, h in checked.items() if len(h) < 4]}
    print(json.dumps({name: {"added": len(extra), "conflicts": conflicts(args.solver, rows, extra)}
                      for name, extra in versions.items()}, indent=2))
