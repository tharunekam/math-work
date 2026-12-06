# Arithmetic of the quarter-integer center

For an interval `[1,N]`, the cost of label `x` is `|4x − (2N+1)|`. The check uses arbitrary nonnegative integers. It encodes Lean natural subtraction by replacing negative differences with zero. For each row it asks whether a counterexample exists in quantifier-free linear integer arithmetic.

| Claim | Solver result for its negation |
| --- | --- |
| For `u < v`, `u` is cheaper exactly when `N < u+v` | UNSAT |
| For `u < v`, `v` is cheaper exactly when `u+v ≤ N` | UNSAT |
| Equal costs imply equal labels | UNSAT |
| For `1 ≤ a < b < c ≤ N`, `w = a+c−b` is strictly interior, satisfies `w+b = a+c`, and costs less than at least one extreme | UNSAT |
| If additionally `N < a+b`, then `w = a+b−c` lies in `[1,a)`, satisfies `w+c = a+b`, and costs less than `c` | UNSAT |
| If additionally `b+c ≤ N`, then `w = b+c−a` lies in `(c,N]`, satisfies `w+a = b+c`, and costs less than `a` | UNSAT |

Run from the repository root with Python 3 and the system Z3 shared library available.

```sh
python3 -I research/math-fleet/workers/w872/turnpike/check_centered_arithmetic.py
```

The run used Z3 `4.13.3.0`, exited with status `0`, and printed the following result.

```json
{"negated_claims": {"injective": "unsat", "inner": "unsat", "left_cheaper_iff": "unsat", "left_outer": "unsat", "right_cheaper_iff": "unsat", "right_outer": "unsat"}, "solver": "4.13.3.0"}
```

The [script](../turnpike/check_centered_arithmetic.py) has SHA-256 `b55929259fe6e6e06fa91f644326c8d2d38486f6d1f24dba3d83657b466faca1`. This receipt covers the integer arithmetic. The statements in [W872CenteredExchange.lean](../lean/W872CenteredExchange.lean) also use signed-triple uniqueness and local minimality. Their Lean kernel check remains pending.
