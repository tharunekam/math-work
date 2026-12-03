#!/usr/bin/env python3
"""Assemble the faithful statement and exact standalone proof; never edit the checker."""
from pathlib import Path
import hashlib
import json

root = Path(__file__).resolve().parent
namespace = "OMA.S_mo_485909"
defs = (root / "MO485909Defs.lean").read_text()
row_start = defs.index("noncomputable def row")
definitions = defs[:row_start]
assert definitions.count("namespace " + namespace) == 1
imports, definition_body = [], []
for line in definitions.splitlines():
    (imports if line.startswith("import ") else definition_body).append(line)
source_comment = """/-
MathOverflow 485909 asks whether Lp-norm convergence and bilateral almost-uniform
convergence imply right almost-uniform convergence for arbitrary semifinite
von Neumann algebras when p >= 2. This states a counterexample at p = 2, which
answers that universal question in the negative.

The algebra is the uniformly operator-norm-bounded product of M_(2^j)(C).
The operator norm is the Euclidean Hilbert-space operator norm, not the entrywise
norm. On positive elements the trace is sum_j 2^(-j) Tr(A_j). The proof also
verifies its concrete von Neumann realization and the faithful normal semifinite
trace laws, including arbitrary directed strong-operator nets. Its final solution
depends on that model certificate. No finiteness of the total trace is assumed.
Finite energy for every sequence term is included explicitly, and l2Norm is the
square root of tau(x* x) on those elements. Both convergence definitions quantify
over every orthogonal projection in the algebra, including nondiagonal ones.

Source: https://mathoverflow.net/questions/485909
The row-matrix-unit construction has related precedents in Defant and Junge,
J. Funct. Anal. 206 (2004), 322-355, Example 6.5. Historical priority of this exact
answer is not asserted.
-/
"""
target = """∃ x : ℕ → Algebra,
    (∀ n, energy (x n) < ⊤) ∧
    Tendsto (fun n => l2Norm (x n)) atTop (𝓝 0) ∧
    BilaterallyAlmostUniformlyZero x ∧ ¬ AlmostUniformlyZero x"""
statement = "\n".join(imports) + "\n\n" + source_comment + "\n" + "\n".join(definition_body)
statement += "\ntheorem main : " + target + " := by\n  sorry\n\nend " + namespace + "\n"

parts = ["open scoped Matrix.Norms.L2Operator Topology ENNReal\nopen Filter\n\nnamespace "
         + namespace + "\n\n" + defs[row_start:]]
proof_imports = []
for module in ["Enumeration", "Matrix", "Convergence", "NonAU", "Model", "Main"]:
    text = (root / ("MO485909" + module + ".lean")).read_text()
    body = []
    for line in text.splitlines():
        if line.startswith("import Mathlib"):
            if line not in proof_imports:
                proof_imports.append(line)
        elif line.startswith("import ") or line.startswith("#print axioms "):
            continue
        else:
            body.append(line)
    parts.append("-- Component: MO485909" + module + ".lean\n" + "\n".join(body))
proof = "import OMAStatements.S_mo_485909\n" + "\n".join(proof_imports) + "\n\n"
proof += "\n\n".join(parts)
proof += "\n\ntheorem OMA.solution : type_of% @OMA.S_mo_485909.main := by\n"
proof += "  exact OMA.S_mo_485909.full_counterexample\n"
assert "sorry" not in proof
assert proof.count("theorem OMA.solution") == 1
assert statement.count("sorry") == 1
for name, content in [("statement", statement), ("proof", proof)]:
    path = root / ("mo-485909-" + name + ".lean")
    path.write_text(content)
    print(json.dumps({"kind": name, "path": str(path), "bytes": len(content.encode()),
                      "sha256": hashlib.sha256(content.encode()).hexdigest(),
                      "verification": "assembled candidate; official check still required"}))
