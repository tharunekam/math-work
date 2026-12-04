"""Translate the arithmetic query into an ordinary Lean theorem to be proved.

The generated file invokes Lean's proof-producing grind tactic. It contains
no solver result, axiom, sorry, external oracle, or claim of compilation.
"""

from pathlib import Path
import argparse
import json
from presburger_search import z3


ROOT = Path(__file__).resolve().parent


def lean(expr):
    if z3.is_int_value(expr):
        value = expr.as_long()
        return f"({value} : ℤ)"
    if z3.is_true(expr):
        return "True"
    if z3.is_false(expr):
        return "False"
    kind = expr.decl().kind()
    children = [lean(c) for c in expr.children()]
    if kind == z3.Z3_OP_UNINTERPRETED and not children:
        return str(expr.decl().name())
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
    if kind == z3.Z3_OP_ITE:
        return f"(if {children[0]} then {children[1]} else {children[2]})"
    if kind == z3.Z3_OP_DISTINCT:
        return "(" + " ∧ ".join(f"({a} ≠ {b})" for i, a in enumerate(children)
                                  for b in children[i + 1:]) + ")"
    raise ValueError(f"Unsupported node {kind}: {expr}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("query", type=Path)
    parser.add_argument("--output", type=Path, default=ROOT / "CoverageArithmetic.lean")
    args = parser.parse_args()
    constraints = z3.parse_smt2_file(str(args.query))
    variables = {}
    visited = set()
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
    lines = [
        "import Mathlib",
        "",
        "/-! Research arithmetic certificate. This file is not a submission and",
        "has no claimed compiler acceptance. The ordinary Lean tactic below must",
        "construct a kernel-checkable proof of the exact unbounded constraints. -/",
        "",
        "namespace MathFleetW11.KaprekarCoverageResearch",
        "",
        "set_option maxRecDepth 1000000 in",
        "set_option maxHeartbeats 40000000 in",
        "theorem arithmetic_exclusion",
    ]
    for i in range(0, len(names), 8):
        lines.append("    (" + " ".join(names[i:i + 8]) + " : ℤ)")
    for i, condition in enumerate(constraints):
        lines.append(f"    (c{i:04d} : {lean(condition)})")
    lines += [
        "    : False := by",
        "  grind (splits := 1000) (liaSteps := 2000000) only []",
        "",
        "end MathFleetW11.KaprekarCoverageResearch",
        "",
        "#print axioms MathFleetW11.KaprekarCoverageResearch.arithmetic_exclusion",
        "",
    ]
    text = "\n".join(lines)
    args.output.write_text(text)
    print(json.dumps({"query": str(args.query), "output": str(args.output),
                      "integer_variables": len(names), "constraints": len(constraints),
                      "source_bytes": len(text.encode()), "compiler_checked": False}, indent=2))


if __name__ == "__main__":
    main()
