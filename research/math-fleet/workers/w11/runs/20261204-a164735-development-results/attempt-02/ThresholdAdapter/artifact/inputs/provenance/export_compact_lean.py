"""Emit a kernel-proof attempt without expanding min/max DAGs exponentially.

The translation recognizes only syntactically exact min/max conditionals.
It supplies no SMT result as a proof, axiom, or oracle.
"""
from pathlib import Path
import argparse
import hashlib
import json
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent.parent / "discrete/a164735-classification"))
from presburger_search import z3


def lean(expr):
    if z3.is_int_value(expr):
        return f"({expr.as_long()} : ℤ)"
    if z3.is_true(expr):
        return "True"
    if z3.is_false(expr):
        return "False"
    kind = expr.decl().kind()
    args = expr.children()
    if kind == z3.Z3_OP_UNINTERPRETED and not args:
        return str(expr.decl().name())
    if kind == z3.Z3_OP_ITE:
        condition, yes, no = args
        if condition.decl().kind() in (z3.Z3_OP_LE, z3.Z3_OP_GE):
            a, b = condition.children()
            if (z3.eq(a, yes) and z3.eq(b, no)) or (z3.eq(a, no) and z3.eq(b, yes)):
                le = condition.decl().kind() == z3.Z3_OP_LE
                forward = z3.eq(a, yes)
                operator = "min" if le == forward else "max"
                return f"({operator} {lean(a)} {lean(b)})"
        return f"(if {lean(condition)} then {lean(yes)} else {lean(no)})"
    children = [lean(a) for a in args]
    infix = {z3.Z3_OP_ADD: " + ", z3.Z3_OP_SUB: " - ", z3.Z3_OP_MUL: " * ",
             z3.Z3_OP_AND: " ∧ ", z3.Z3_OP_OR: " ∨ ", z3.Z3_OP_EQ: " = ",
             z3.Z3_OP_LE: " ≤ ", z3.Z3_OP_GE: " ≥ ", z3.Z3_OP_LT: " < ",
             z3.Z3_OP_GT: " > ", z3.Z3_OP_IMPLIES: " → "}
    if kind in infix:
        return "(" + infix[kind].join(children) + ")"
    if kind == z3.Z3_OP_NOT:
        return "(¬ " + children[0] + ")"
    if kind == z3.Z3_OP_UMINUS:
        return "(- " + children[0] + ")"
    if kind == z3.Z3_OP_DISTINCT:
        pairs = [f"({a} ≠ {b})" for i, a in enumerate(children) for b in children[i+1:]]
        return "(" + " ∧ ".join(pairs) + ")"
    raise ValueError(f"Unsupported node {kind}: {expr}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("query", type=Path)
    parser.add_argument("--output", type=Path, default=ROOT / "NoNineArithmetic.lean")
    parser.add_argument("--theorem", default="noNine_arithmetic_exclusion")
    args = parser.parse_args()
    constraints = z3.parse_smt2_file(str(args.query))
    variables, visited = {}, set()
    stack = list(constraints)
    while stack:
        expr = stack.pop()
        if expr.get_id() in visited:
            continue
        visited.add(expr.get_id())
        if z3.is_const(expr) and expr.decl().kind() == z3.Z3_OP_UNINTERPRETED:
            assert expr.sort().kind() == z3.Z3_INT_SORT
            variables[str(expr.decl().name())] = expr
        stack.extend(expr.children())
    names = sorted(variables)
    lines = ["import Mathlib", "",
        "/-! Research proof attempt for the exact recovered arithmetic leaf.",
        "No external solver result is assumed. Compilation and a canonical",
        "adapter are still required; this is not an official submission. -/", "",
        "namespace MathFleetW11.KaprekarCoverageResearch", "",
        "set_option maxRecDepth 1000000 in",
        "set_option maxHeartbeats 40000000 in",
        "theorem " + args.theorem]
    for i in range(0, len(names), 8):
        lines.append("    (" + " ".join(names[i:i+8]) + " : ℤ)")
    for i, condition in enumerate(constraints):
        lines.append(f"    (c{i:04d} : {lean(condition)})")
    lines += ["    : False := by",
              "  grind (splits := 1000) (liaSteps := 2000000) only [max_def, min_def]",
              "", "end MathFleetW11.KaprekarCoverageResearch", ""]
    text = "\n".join(lines)
    args.output.write_text(text)
    report = {"research_only": True, "official_checked": False,
              "query": str(args.query), "query_sha256": hashlib.sha256(args.query.read_bytes()).hexdigest(),
              "output": str(args.output), "source_sha256": hashlib.sha256(text.encode()).hexdigest(),
              "source_bytes": len(text.encode()), "integer_variables": len(names),
              "constraints": len(constraints), "theorem": "MathFleetW11.KaprekarCoverageResearch."+args.theorem,
              "compiler_checked": False}
    args.output.with_suffix(".json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
