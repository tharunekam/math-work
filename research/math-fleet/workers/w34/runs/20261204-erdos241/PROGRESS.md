# Erdős 241: checked structural and interval helper milestone

## Root target remains open

The full asymptotic target is still unproved. `ProofSkeleton.lean` contains one explicit `sorry` and is excluded from development checker requests. The worker remains `IN_PROGRESS`; `official_checked=false`. There is no submission PR, no upstream merge, and no `READY_FOR_PUBLISH` claim.

## Verified development milestone

Source commit: `a01d61101eceda448af7853bfbb111e35acf7d83`.

[Run 47410446985](https://github.com/tharunekam/math-work/actions/runs/47410446985) completed successfully on 2026-12-04 at 19:41:45 UTC. Its exact original [development receipt](checks/run-47410446985/artifact/development-receipt.json), [invocation records and logs](checks/run-47410446985/artifact/), and [artifact provenance](checks/run-47410446985/provenance.json) are preserved alongside this packet. The original [GitHub artifact](https://github.com/tharunekam/math-work/actions/runs/47410446985/artifacts/15881763776) contains the same 72 text members.

All 11 modules compiled and all 82 requested declarations passed the standard-axiom audit. All 22 recorded Lean invocations exited zero. Audited axioms are limited to `propext`, `Classical.choice`, and `Quot.sound`. The 11 checked sources contain no `sorry`, `admit`, custom `axiom`, `unsafe`, or `partial` tokens outside comments and strings.

| Module | Audited declarations |
| --- | ---: |
| W34Signed | 5 |
| W34Affine | 10 |
| W34SignedCount | 10 |
| W34Difference | 8 |
| W34WeightedInterval | 5 |
| W34SignedFiber | 7 |
| W34SignedSupport | 5 |
| W34R4Interval | 16 |
| W34R4Rigidity | 6 |
| W34Deficit | 5 |
| W34R4Sharp | 5 |
| **Total** | **82** |

The runtime is Lean 4.33.1, FormalConjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Receipt SHA256: `bf607941c0c216a2fbaf33bb8d286f6b04a8c28251ebe3e0f2559e15dc40ce30`. Artifact ZIP SHA256: `9172f332c46ed813b1b4d7c8dee65db9e9b4370945505520bd22d1e73045dbf3`.

Nine compile logs are empty. Four style warnings remain for cleanup: W34Deficit line 9 has an unused `DecidableEq` section variable; line 16 has an unused `nsmul_eq_mul` simp argument; line 87 has an unnecessary `<;>`; W34R4Sharp line 18 has an unused `nsmul_eq_mul` simp argument. These warnings do not invalidate the successful development receipt. The full official upstream checker has not been run.

## Mathematical scope and remaining gap

The checked helper chain uses the repeated-multiset B3 condition. It proves affine invariance and padding, signed-triple uniqueness, the exact nondegenerate signed-image count k²(k−1)/2, its disjointness from A, and the full signed-image count k²(k−1)/2+k. For A⊆[1,N], the elementary support bound is k²(k−1)/2+k≤3N−2.

The exact signed-sum count is the classical formalization target from Bravo, Ruiz and Trujillo (2012), Theorem 3: https://revistas.unal.edu.co/index.php/recolma/article/download/31840/31872/116356 . It does not establish the root asymptotic.

The difference-intersection identity D∩(D+(a−b))=(a−A)∪(A−b), with overlap {0,a−b} for distinct a,b∈A, gives cardinality 2k−2. Related B3 difference geometry appears in §3.1 of https://people.maths.ox.ac.uk/savery/Papers/inducedinduced.pdf .

For an off-difference shift t∉A−A and A⊆[L,U], the checked representation bound is (2(U−L)+|t|) r4(A,t)≤4|A|(U−L). Singleton-fiber rigidity and deficit identities also give the exact finite correction r4(A,t)≤2|A|−2, interpreted with natural subtraction when A is empty.

The full asymptotic f(N,3)~N^(1/3) remains unresolved. In particular, these interval and finite correction lemmas do not yet produce the required asymptotic upper-bound coefficient 1. The next research step is an argument combining shifts or using additional structure to close that gap, while preserving the exact root theorem.

## Earlier checked baseline

Run 47403271969 accepted the four initial signed-sum uniqueness declarations. Its original receipts are preserved in checks/run-47403271969, with source commit `8b741929b8d9e078a68ec92c8e10e0089e213c61`. Later failed and partially passing runs remain preserved as diagnostic history.
