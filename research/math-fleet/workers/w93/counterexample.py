"""DIMACS for a counterexample to w93's exact 16-vertex H3."""
import argparse
import itertools
import sys

combinations = itertools.combinations
VERTICES = tuple(range(16))
FIXED = {(6, 7, 8): True, (7, 8, 9): False, (6, 7, 9): True,
         (6, 8, 9): True, (3, 4, 5): False, (10, 11, 12): False,
         (7, 9, 10): True}


def counterexample(require_false_five):
    variables = {}
    clauses = []

    def var(key):
        return variables.setdefault(key, len(variables) + 1)

    for triple in combinations(VERTICES, 3):
        var(triple)
    for quadruple in combinations(VERTICES, 4):
        triples = list(combinations(quadruple, 3))
        for bits in itertools.product((False, True), repeat=4):
            a, b, c, d = bits
            if a == b == c or (a == b and c == d) or b == c == d:
                continue
            clauses.append([-var(t) if bit else var(t) for t, bit in zip(triples, bits)])

    for subset in combinations(VERTICES, 5):
        clauses.append([-var(t) for t in combinations(subset, 3)])
    for subset in combinations(VERTICES, 6):
        clauses.append([var(t) for t in combinations(subset, 3)])

    if require_false_five:
        witnesses = []
        for subset in combinations(VERTICES, 5):
            witness = var(("false-five", subset))
            witnesses.append(witness)
            clauses.extend([[-witness, -var(t)] for t in combinations(subset, 3)])
        clauses.append(witnesses)

    for triple, sign in FIXED.items():
        clauses.append([var(triple) if sign else -var(triple)])

    for false_size, true_size in ((4, 4), (5, 3)):
        for sign, size in ((False, false_size), (True, true_size)):
            for subset in combinations(VERTICES, size):
                triples = zip(subset, subset[1:], subset[2:])
                endpoint = var(("chain", sign, size, subset[0], subset[-1]))
                clauses.append([(-var(t) if sign else var(t)) for t in triples] + [endpoint])
        for lo, hi in combinations(VERTICES, 2):
            if hi - lo + 1 >= max(false_size, true_size):
                left = var(("chain", False, false_size, lo, hi))
                right = var(("chain", True, true_size, lo, hi))
                clauses.append([-left, -right])
    return len(variables), clauses


def solve_with_z3(nvars, clauses):
    import ctypes
    import ctypes.util
    lib = ctypes.CDLL(ctypes.util.find_library("z3") or "libz3.so.4")
    ptr = ctypes.c_void_p
    lib.Z3_mk_config.restype = ptr
    lib.Z3_mk_context.argtypes = [ptr]
    lib.Z3_mk_context.restype = ptr
    lib.Z3_eval_smtlib2_string.argtypes = [ptr, ctypes.c_char_p]
    lib.Z3_eval_smtlib2_string.restype = ctypes.c_char_p
    lib.Z3_del_context.argtypes = [ptr]
    lib.Z3_del_config.argtypes = [ptr]
    cfg = lib.Z3_mk_config()
    ctx = lib.Z3_mk_context(cfg)
    try:
        commands = ["(set-logic QF_UF)", "(set-option :timeout 90000)"]
        commands.extend(f"(declare-const b{i} Bool)" for i in range(1, nvars + 1))
        for clause in clauses:
            atoms = [f"b{i}" if i > 0 else f"(not b{-i})" for i in clause]
            commands.append("(assert (or " + " ".join(atoms) + "))")
        commands.append("(check-sat)")
        return lib.Z3_eval_smtlib2_string(ctx, "\n".join(commands).encode()).decode().strip()
    finally:
        lib.Z3_del_context(ctx)
        lib.Z3_del_config(cfg)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--omit-false-five", action="store_true")
    parser.add_argument("--z3", action="store_true")
    args = parser.parse_args()
    nvars, clauses = counterexample(not args.omit_false_five)
    if args.z3:
        verdict = solve_with_z3(nvars, clauses)
        print(f"variables={nvars} clauses={len(clauses)} solver={verdict}")
        sys.exit(0 if verdict == "unsat" else 1)
    print(f"p cnf {nvars} {len(clauses)}")
    for clause in clauses:
        print(*clause, 0)
