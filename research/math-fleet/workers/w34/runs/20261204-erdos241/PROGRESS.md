# Erdős 241: checked structural and interval helper milestone

## Root target remains open

The full asymptotic target is still unproved. `ProofSkeleton.lean` contains one explicit `sorry` and is excluded from development checker requests. The worker remains `IN_PROGRESS`; `official_checked=false`. There is no submission PR, no upstream merge, and no `READY_FOR_PUBLISH` claim.

## Verified development milestone

Latest passing source commit: `2472a3fee92da4b7940c5c5b6bb548fa47eb4d22`.

[Run 47417105044](https://github.com/tharunekam/math-work/actions/runs/47417105044) completed successfully on 2026-12-04 at 20:20:43 UTC. Its exact original [development receipt](checks/run-47417105044/artifact/development-receipt.json), [invocation records and logs](checks/run-47417105044/artifact/), and [artifact provenance](checks/run-47417105044/provenance.json) are preserved alongside this packet. The original [GitHub artifact](https://github.com/tharunekam/math-work/actions/runs/47417105044/artifacts/15883344520) contains the same 96 text members.

All 15 modules compiled, all 113 requested declarations passed the standard-axiom audit, and all 30 recorded Lean invocations exited zero. Every compile log is empty; there are zero style warnings. Audited axioms are limited to `propext`, `Classical.choice`, and `Quot.sound`. The preceding complete source scan found no `sorry`, `admit`, custom `axiom`, `unsafe`, or `partial` tokens in these helpers outside comments and strings; this rerun changes only the removal of the redundant `change` block.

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
| W34Maximum | 10 |
| W34R4Difference | 9 |
| W34Energy | 8 |
| W34EnergyNormalize | 4 |
| **Total** | **113** |

The runtime is Lean 4.33.1, FormalConjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Receipt SHA256: `761ab4f5cfea890d21bbfa369600d10da78e9e0504143ae2c2c347f96578141c`. ZIP SHA256: `0814672b6d14e17ba775f0338b4b7ba73a0e0350335a5d588ad409c424389045`.

The first complete 113-declaration receipt and its single style warning remain preserved in checks/run-47416372696. Earlier clean 101-declaration and failed Energy109 receipts remain in checks/run-47414683274 and checks/run-47415504880. No development rerun is pending at this checkpoint. The full official upstream checker has not been run.

## Mathematical scope and remaining gap

The checked helper chain uses the repeated-multiset B3 condition. It proves affine invariance and padding, signed-triple uniqueness, the exact nondegenerate signed-image count k²(k−1)/2, its disjointness from A, and the full signed-image count k²(k−1)/2+k. For A⊆[1,N], the elementary support bound is k²(k−1)/2+k≤3N−2.

The exact signed-sum count is the classical formalization target from Bravo, Ruiz and Trujillo (2012), Theorem 3: https://revistas.unal.edu.co/index.php/recolma/article/download/31840/31872/116356 . It does not establish the root asymptotic.

The difference-intersection identity D∩(D+(a−b))=(a−A)∪(A−b), with overlap {0,a−b} for distinct a,b∈A, gives cardinality 2k−2. Related B3 difference geometry appears in §3.1 of https://people.maths.ox.ac.uk/savery/Papers/inducedinduced.pdf .

For an off-difference shift t∉A−A and A⊆[L,U], the checked representation bound is (2(U−L)+|t|) r4(A,t)≤4|A|(U−L). Singleton-fiber rigidity and deficit identities also give the exact finite correction r4(A,t)≤2|A|−2, interpreted with natural subtraction when A is empty.

The Maximum module now proves finite candidate-maximizer existence and monotonicity, together with the elementary bound for the upstream defining expression. The R4Difference module proves R4(0)=2m²−m and R4(d)=4m−4 for every nonzero d∈A−A.

The Energy module now proves the subtraction-free identity E6(A,0)+9m²=6m³+4m for m=|A|, including empty and singleton sets. Four EnergyNormalize lemmas also establish the weighted-difference normalization used in the research notes.

The full asymptotic f(N,3)~N^(1/3) remains unresolved. In particular, these interval and finite correction lemmas do not yet produce the required asymptotic upper-bound coefficient 1. The next research step is an argument combining shifts or using additional structure to close that gap, while preserving the exact root theorem.

## Earlier checked baseline

Run 47403271969 accepted the four initial signed-sum uniqueness declarations. Its original receipts are preserved in checks/run-47403271969, with source commit `8b741929b8d9e078a68ec92c8e10e0089e213c61`. Later failed and partially passing runs remain preserved as diagnostic history.

## Research barriers and finite compatibility checkpoint

[RESEARCH_BARRIERS.md](RESEARCH_BARRIERS.md) records a proof that the limiting triple-convolution cap already implies all of the derived marginal/interval constraints, and an explicit uniform-measure witness feasible at λ=8/3. This is a barrier for that relaxation, not an integer B3 construction. It also records a near-saturation dilation certificate, the concentrated difference-set energy identities, and exact qualifications needed for cyclic reductions.

The exact validation scripts in validation/cyclic-scope-replay.py and validation/joint-certificate-replay.py have passed. The latter enumerates all 314 B3 subsets of {0,…,12}, checks 3,080 represented off-difference shifts and 36 exactly saturated shifts, and verifies the moment and support-cancellation identities. These finite calculations are diagnostics rather than proofs of the infinite claims. Their exact stdout, runtime version, and source hashes are preserved in the adjacent JSON receipts.

The R4 formulas, the subtraction-free sixth-energy identity E6+9m²=6m³+4m, and the difference-normalization identities are now compiler-verified in the 113-declaration milestone. The next research target is joint discrete structure that the marginal profile relaxation discards. The root theorem, status and one-sorry count remain unchanged.

## Discrete spectrum research checkpoint

[RESEARCH_DISCRETE_SPECTRUM.md](RESEARCH_DISCRETE_SPECTRUM.md) records the all-frequency identities, the Boolean indicator constraints, and the exact two-point spectral stability calculation. It distinguishes these from the weaker positive semidefinite graph relaxation, for which an explicit primary-source family has the same limiting moments 1,2,4,8 at cubic coefficient2. Exact symbolic derivations are preserved in validation/spectral-algebra-replay.py and its receipt. These calculations do not close the root gap or replace the missing density argument.

## Joint modular-energy research candidate

[RESEARCH_MODULAR_ENERGY.md](RESEARCH_MODULAR_ENERGY.md) gives a complete written tensorization and smoothing argument with the finite bound Q·E_Q(A)/(N·m)≤2/c_*+60(Qm/N)^(1/4), assuming m≥2 and Qm≤N. It derives a conditional occupancy criterion for coefficient one and identifies why choosing a modulus near m² does not meet the small-error condition. The analytic proof is not yet formalized, and the required occupancy condition for arbitrary B3 sets is not established.

The manifest now additionally requests W34ModularAlgebra.quadratic_smoothing_envelope (16 modules / 114 declarations total). That lemma checks only the explicit real-algebra implication used for the constant60; its analytic premise remains a hypothesis. It awaits its own checker receipt, separate from the clean113 milestone above.

A bounded upstream PR refresh is preserved in [the audit record](audits/upstream-pr-audit-20261204T201813Z.json). It found no new actionable source changes in its stated search/direct-check scope and left existing owners and filings untouched.
