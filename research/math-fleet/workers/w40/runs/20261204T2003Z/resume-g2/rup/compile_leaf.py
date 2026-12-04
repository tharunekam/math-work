"""Compile one trimmed positive-hint LRAT certificate to ordinary Lean proof terms.

The generated theorem uses P n for the original DIMACS variable n (one based).
It assumes each exact input clause, in file order, expressed as the curried
contradiction of its falsifying assignment, and concludes False. Lean verifies
all the applications. The generator and LRAT parser are outside the trust base.
"""
import argparse
from pathlib import Path


def literal(lit):
    return f"(P {lit})" if lit > 0 else f"(¬ P {-lit})"


def clause_type(clause):
    return " → ".join([*(literal(-lit) for lit in clause), "False"])


def read_inputs(path):
    clauses = {}
    pending = []
    for line in path.read_text().splitlines():
        words = line.split()
        if not words or words[0] == "c":
            continue
        if words[0] == "p":
            _, _, variables, count = words
            continue
        for number in map(int, words):
            if number == 0:
                clauses[len(clauses) + 1] = pending
                pending = []
            else:
                assert 0 < abs(number) <= int(variables)
                pending.append(number)
    assert not pending and len(clauses) == int(count)
    return clauses


def compile_step(clause, hints, clauses):
    # known[l] is a term proving the signed literal l in this local context.
    known = {}
    lines = []
    if clause:
        args = []
        for j, lit in enumerate(clause):
            name = f"z{j}"
            args.append(name)
            known[-lit] = name
        lines.append("fun " + " ".join(args) + " =>")
    for j, hint in enumerate(hints):
        reason = clauses[hint]
        unassigned = [lit for lit in reason if -lit not in known]
        assert len(unassigned) <= 1, (hint, unassigned)
        args = " ".join(known.get(-lit, "x") for lit in reason)
        application = f"c{hint} {args}".rstrip()
        if not unassigned:
            lines.append(application)
            return lines
        unit, = unassigned
        assert unit not in known
        expression = f"fun x => {application}"
        if unit > 0:
            expression = f"Classical.byContradiction ({expression})"
        name = f"u{j}"
        known[unit] = name
        lines.append(f"have {name} : {literal(unit)} := {expression}")
    raise ValueError("RUP chain ended without a conflict")


def generate(cnf, lrat, out):
    clauses = read_inputs(cnf)
    base = len(clauses)
    with out.open("w") as o:
        def emit(s):
            print(s, file=o)
        emit("import Init")
        emit("set_option maxRecDepth 100000")
        emit("set_option maxHeartbeats 0")
        emit("set_option linter.unusedVariables false")
        emit("namespace W40Leaf")
        emit("theorem unsat (P : Nat → Prop)")
        for i, c in clauses.items():
            emit(f"    (c{i} : {clause_type(c)})")
        emit("    : False :=")
        for line in lrat.read_text().splitlines():
            ints = list(map(int, line.split()))
            cid = ints[0]
            split = ints.index(0)
            c = ints[1:split]
            assert cid not in clauses and ints[-1] == 0
            hints = ints[split+1:-1]
            assert all(h in clauses for h in hints)
            steps = compile_step(c, hints, clauses)
            emit(f"  have c{cid} : {clause_type(c)} :=")
            emit("    " + "\n    ".join(steps))
            clauses[cid] = c
        assert not c
        emit(f"  c{cid}")
        emit("#print axioms unsat")
        emit("end W40Leaf")
    return base, len(clauses) - base


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cnf", type=Path)
    parser.add_argument("lrat", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    print(generate(args.cnf, args.lrat, args.output))
