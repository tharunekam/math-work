"""Exact signed-stripe strengthening of the published 35-square geometry.

The geometric baseline is read, not modified, from lania980's pinned 09:37
release. Code and receipts stay here; large CNFs use the assigned tmpfs.
The four balances are consequences for every packing, not symmetry assumptions
or fixed holes.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import hashlib
import importlib.util
from itertools import combinations, product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
OUTPUT = Path("/tmp/w10-180210011b6a-packing/strategy")
SOURCE = ROOT.parent / "source-audit" / "release-0937"
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location("packing35_baseline", SOURCE / "prior_model.py")
baseline = importlib.util.module_from_spec(spec)
spec.loader.exec_module(baseline)

N = 35
QUADS = (baseline.rectangle(0, 17, 0, 17), baseline.rectangle(0, 17, 18, 35),
         baseline.rectangle(18, 35, 0, 17), baseline.rectangle(18, 35, 18, 35))
CROSS = {(17, c) for c in range(N)} | {(r, 17) for r in range(N)}
BOARD = {(r, c) for r in range(N) for c in range(N)}


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def cell_score(r, c):
    """Row residue 0-2, 1-2; then the two transposed differences."""
    return tuple((-1 if c % 2 else 1) * ((r % 3 == i) - (r % 3 == 2))
                 for i in (0, 1)) + tuple(
        (-1 if r % 2 else 1) * ((c % 3 == i) - (c % 3 == 2)) for i in (0, 1))


def score(points):
    out = (0, 0, 0, 0)
    for p in points:
        out = add(out, cell_score(*p))
    return out


def patterns():
    # The independently replayed controls retain the exact complete table order.
    return [record[0] for record in json.loads((SOURCE / "local-controls.json").read_text())]


def local(q, code):
    r, c = divmod(code, 64)
    return (34 - r if q >= 2 else r, 34 - c if q % 2 else c)


def orbit_representative(q):
    pts = ((-1, -1), (-1, 1), (1, -1), (1, 1))
    orbit = []
    for a, b, swap in product((1, -1), (1, -1), (0, 1)):
        moved = {((b*y, a*x) if swap else (a*x, b*y)): v
                 for (x, y), v in zip(pts, q)}
        orbit.append(tuple(moved[p] for p in pts))
    return min(orbit)


def budgets():
    directed = []
    reps = set()
    for q in product(range(2, 9), repeat=4):
        x = 15 - sum(q)
        if x not in range(4) or min(q[0]+q[1], q[0]+q[2], q[1]+q[3], q[2]+q[3]) < 5:
            continue
        directed.append(q + (x,))
        reps.add(orbit_representative(q) + (x,))
    assert len(directed) == 207 and len(reps) == 40
    assert Counter(v[-1] for v in directed) == {0: 92, 1: 60, 2: 36, 3: 19}
    return directed, sorted(reps)


class CounterCNF:
    """Full-adder counter: a propositional definition of an integer sum."""
    def __init__(self, next_id, clauses):
        self.n = next_id
        self.clauses = clauses
        self.gates = []

    def new(self):
        self.n += 1
        return self.n

    def full_adder(self, a, b, c):
        s, carry = self.new(), self.new()
        for bits in product((False, True), repeat=3):
            parity = sum(bits) % 2
            self.clauses.append([(-v if z else v) for v, z in zip((a, b, c), bits)]
                                + ([s] if parity else [-s]))
        self.clauses.extend([[-a, -b, carry], [-a, -c, carry], [-b, -c, carry],
                             [a, b, -carry], [a, c, -carry], [b, c, -carry]])
        self.gates.append(("full", (a, b, c), (s, carry)))
        return s, carry

    def half_adder(self, a, b):
        s, carry = self.new(), self.new()
        self.clauses.extend([[a, b, -s], [-a, -b, -s], [a, -b, s], [-a, b, s],
                             [-a, -b, carry], [a, -carry], [b, -carry]])
        self.gates.append(("half", (a, b), (s, carry)))
        return s, carry

    def sum_bits(self, literals):
        pending = defaultdict(list)
        pending[0].extend(literals)
        out = []
        level = 0
        while pending:
            row = pending.pop(level, [])
            while len(row) >= 3:
                a, b, c = row.pop(), row.pop(), row.pop()
                s, carry = self.full_adder(a, b, c)
                row.append(s)
                pending[level+1].append(carry)
            if len(row) == 2:
                s, carry = self.half_adder(*row)
                row = [s]
                pending[level+1].append(carry)
            out.append(row[0] if row else None)
            level += 1
        return out

    def exact_sum(self, literals, total):
        bits = self.sum_bits(literals)
        if total < 0 or total >= 2 ** len(bits):
            self.clauses.append([])
            return
        for i, lit in enumerate(bits):
            wanted = bool((total >> i) & 1)
            if lit is None:
                if wanted:
                    self.clauses.append([])
            else:
                self.clauses.append([lit if wanted else -lit])


def add_stripes(hv, number, clauses):
    builder = CounterCNF(number, clauses)
    records = []
    for axis in range(4):
        positive = [v for p, v in sorted(hv.items()) if cell_score(*p)[axis] == 1]
        negative = [v for p, v in sorted(hv.items()) if cell_score(*p)[axis] == -1]
        # sum positive h - sum negative h = 1
        # iff sum positive h + sum negative (not h) = 1 + len(negative).
        first_n, first_c = builder.n, len(clauses)
        builder.exact_sum(positive + [-v for v in negative], 1 + len(negative))
        records.append(dict(component=axis, positive=len(positive), negative=len(negative),
                            exact_sum=1+len(negative), auxiliary_variables=builder.n-first_n,
                            clauses=len(clauses)-first_c))
    return builder.n, records


def add_signed_stripes(clauses, hv, num):
    """Mutate clauses with four valid balances and return the new maximum ID.

    ``hv`` must map every cell of the full ordinary 35x35 board to its hole
    variable. This has no requirement on regional caps or catalog cardinality.
    It does not impose a symmetry, any predetermined hole, or a tile count.
    """
    assert set(hv) == BOARD, "Signed total-hole balances require the entire board."
    assert len(set(hv.values())) == 1225 and max(hv.values()) <= num
    return add_stripes(hv, num, clauses)[0]


def parity_constraints(hv, number, clauses):
    # Exactly the latest release's six XOR constraints, kept for A/B comparison.
    for axis in (0, 1):
        for residue in range(3):
            ids = [hv[p] for p in sorted(hv) if p[axis] % 3 == residue]
            current = ids[0]
            for new in ids[1:]:
                number += 1
                y, x = number, current
                clauses.extend([[-x, -new, -y], [x, new, -y],
                                [x, -new, y], [-x, new, y]])
                current = y
            clauses.append([current if residue == 2 else -current])
    return number


def build(caps, strengthened=True):
    assert len(caps) == 5 and sum(caps) == 15
    groups = list(QUADS) + [CROSS]
    tiles, hv, number, clauses = baseline.exact_cover(groups, caps)
    ps = patterns()
    for q, cap in enumerate(caps[:4]):
        if cap not in (2, 3):
            continue
        flags = []
        by = {p: [] for p in QUADS[q]}
        for pattern in ps:
            if len(pattern) != cap:
                continue
            number += 1
            flags.append(number)
            for p in (local(q, code) for code in pattern):
                clauses.append([-number, hv[p]])
                by[p].append(number)
        clauses.append(flags)
        for p in sorted(by):
            clauses.append([-hv[p]] + by[p])
    number = parity_constraints(hv, number, clauses)
    before = dict(variables=number, clauses=len(clauses))
    stripe_data = []
    if strengthened:
        number, stripe_data = add_stripes(hv, number, clauses)
    return tiles, hv, number, clauses, before, stripe_data


def write_case(caps, strengthened=True):
    tag = "q" + "-".join(map(str, caps[:4])) + "_x" + str(caps[4])
    tag += "_stripes" if strengthened else "_baseline"
    dest = OUTPUT / "cnf" / (tag + ".cnf")
    dest.parent.mkdir(parents=True, exist_ok=True)
    tiles, hv, n, clauses, before, stripe_data = build(caps, strengthened)
    with dest.open("w", encoding="ascii", newline="\n") as f:
        f.write(f"p cnf {n} {len(clauses)}\n")
        for clause in clauses:
            f.write(" ".join(map(str, clause)) + " 0\n")
    data = dict(case=tag, caps=caps, full_board=True, placements=len(tiles),
                hole_variables=len(hv), variables=n, clauses=len(clauses), baseline=before,
                stripe_constraints=stripe_data, cnf=str(dest),
                sha256=hashlib.sha256(dest.read_bytes()).hexdigest())
    (dest.with_suffix(".json")).write_text(json.dumps(data, indent=2) + "\n")
    return data


def check_algebra_and_circuits():
    assert score(BOARD) == (1, 1, 1, 1)
    for tile in baseline.PYRAMIDS:
        assert len(baseline.cells(tile)) == 5
        assert score(baseline.cells(tile)) == (0, 0, 0, 0)
    # Independent finite truth-table checks of both gates, including signed inputs.
    gate_checks = 0
    for arity in (2, 3):
        for signs in product((-1, 1), repeat=arity):
            cs = []
            b = CounterCNF(arity, cs)
            inputs = tuple((i+1)*z for i, z in enumerate(signs))
            outputs = b.half_adder(*inputs) if arity == 2 else b.full_adder(*inputs)
            for assignment in product((False, True), repeat=b.n):
                def val(lit):
                    return assignment[abs(lit)-1] == (lit > 0)
                satisfies = all(any(val(lit) for lit in cl) for cl in cs)
                total = sum(val(lit) for lit in inputs)
                correct = val(outputs[0]) == bool(total % 2) and val(outputs[1]) == bool(total // 2)
                assert satisfies == correct
                gate_checks += 1
    # Every small input assignment is extended using independent integer arithmetic;
    # verify the whole counter CNF and whether its fixed value matches that input.
    counter_checks = 0
    for count in range(1, 9):
        for target in range(count+1):
            cs = []
            b = CounterCNF(count, cs)
            inputs = [i if i % 2 else -i for i in range(1, count+1)]
            b.exact_sum(inputs, target)
            for initial in product((False, True), repeat=count):
                values = {i+1: x for i, x in enumerate(initial)}
                def val(lit):
                    return values[abs(lit)] == (lit > 0)
                for _, ins, outs in b.gates:
                    total = sum(val(lit) for lit in ins)
                    values[outs[0]], values[outs[1]] = bool(total % 2), bool(total // 2)
                satisfies = all(any(val(lit) for lit in cl) for cl in cs)
                assert satisfies == (sum(val(lit) for lit in inputs) == target)
                counter_checks += 1
    return dict(board_score=score(BOARD), legal_placements_checked=len(baseline.PYRAMIDS),
                all_tile_scores_zero=True, gate_truth_assignments=gate_checks,
                counter_assignment_target_checks=counter_checks,
                scope="Finite algebra/encoder sanity checks, not a Lean or UNSAT certificate")


def signature_summary():
    ps = patterns()
    table = {}
    for holes in (2, 3):
        counts = Counter(score([divmod(x, 64) for x in pattern]) for pattern in ps if len(pattern) == holes)
        table[str(holes)] = dict(patterns=sum(counts.values()), signatures=len(counts))
    cross = {}
    for holes in range(4):
        counts = Counter(score(h) for h in combinations(sorted(CROSS), holes))
        cross[str(holes)] = dict(hole_sets=sum(counts.values()), signatures=len(counts))
    return dict(corner_catalog=table, cross=cross)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--all-cases", action="store_true")
    parser.add_argument("--case", default="3,3,3,3,3")
    args = parser.parse_args()
    directed, reps = budgets()
    manifest = dict(source_revision="495a5e2f373c278093b098f5fce14fea72b1bca0",
                    directed_budgets=len(directed), d4_budget_representatives=len(reps),
                    budget_representatives=reps,
                    algebra_checks=check_algebra_and_circuits(), signatures=signature_summary(),
                    baseline_sources_sha256={s: hashlib.sha256((SOURCE/s).read_bytes()).hexdigest()
                    for s in ("prior_model.py", "system_geometry.py", "local-controls.json")})
    jobs = reps if args.all_cases else [tuple(map(int, args.case.split(",")))]
    generated = []
    for caps in jobs:
        generated.append(write_case(caps, True))
    if not args.all_cases:
        generated.append(write_case(jobs[0], False))
    manifest["generated"] = generated
    (ROOT / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps({k: manifest[k] for k in ("directed_budgets", "d4_budget_representatives", "algebra_checks", "signatures")}, indent=2))
    for g in generated:
        print(json.dumps(g))


if __name__ == "__main__":
    main()
