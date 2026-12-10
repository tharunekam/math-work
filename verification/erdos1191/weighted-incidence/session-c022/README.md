# Finite weighted-incidence formalization

Session `sess-20261210-0111-c022`. This completed finite proof packet formalizes equations (38)–(39) of the released weighted-incidence derivation. Preserve W96, session3727, e7c4 and polarized-9c42 mathematical attribution.

## Completed scope

| Source | Established result |
|---|---|
| `lemmas/WeightedFiberCauchyC022.lean` | Natural-weight finite Cauchy; exact diagonal-plus-twice-collisions identity |
| `lemmas/WeightedSumsetLowerC022.lean` | Weighted lower bound for an injective sumset in an integer interval, with exact ceiling bin count |
| `lemmas/WeightedMixedDegreeC022.lean` | Weighted mixed-neighbor degree bound and exact label/object transport |
| `lemmas/WeightedSidonBridgeC022.lean` | Sum injectivity and tagged remote-gap uniqueness from the inherited `Consistent` / `Mark` interface |
| `lemmas/WeightedSidonCollisionC022.lean` | Four-category collision budget; final (38), (39), and exact tagged-pair interpretation of mixed weight |

Write `W = sum w(a)`, `V = sum w(a)^2`, `n = sum card(R_j)`, `L_K` for the low short-pair product weight, `M_w` for mixed pair weight, and `q = ceil((2H-1)/(K+1))`. The final module proves

```text
W^2 * sum_j card(R_j)^2 <= 2*q*(M_w + K*V + (n+K)*L_K) + q*V*n
M_w <= 2*K * sum_{participating low pairs (a,b)} w(a)*w(b).
```

The first is also provided with natural subtraction on the left. These statements hold for every natural radius `K`, including zero, and arbitrary natural weights. Sum and remote-gap injectivity are derived from the actual endpoint-code consistency assumptions. Four disjoint key families give budgets `K*V`, `n*L_K`, `K*L_K`, and `M_w`. The final tagged-pair identity verifies that no remote multiplicity is discarded.

## Verification

`milestone.json` binds all five new source hashes, their unchanged endpoint dependency, and the compiled objects actually checked. The pins are Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and FormalConjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Every new module compiled with warnings treated as errors. The final assembly's ten named axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`. Its standalone kernel replay exited zero with empty stderr. The independent final review binds all six source hashes and checks the formulas, endpoint hypotheses, interval endpoints, weights and tagged-pair equality.

The execution host went offline after verification. The exact accepted assembly source and original compile receipt were already preserved as immutable Git objects. Bridge and kernel receipt files explicitly identify reconstruction from the observed successful tool output; they do not invent a run or inaccessible timing fields. Raw reported stdout/stderr are preserved beside them.

This is a native verified research-support result. It is not an official registered-target acceptance. Full bounded-positive-means H2 and Erdős1191(i) remain open; the original polarized note's offset-scale obstruction is unresolved. No new upstream PR or hosted verification job was created. The three finite obligations claimed by this session are complete and released.

## Reproduce

Prepare the pinned FormalConjectures checkout and pinned Mathlib cache. Enter that checkout so `lean` selects Lean 4.33.1, and append the math-work repository root to the `LEAN_PATH` obtained from `lake env printenv LEAN_PATH`. Compile each module using

```sh
lean -DwarningAsError=true -R <math-work-root> \
  -o <math-work-root>/lemmas/<Module>.olean \
  <math-work-root>/lemmas/<Module>.lean
```

Order: `EndpointGapInvolution3727`, `WeightedFiberCauchyC022`, `WeightedMixedDegreeC022`, `WeightedSumsetLowerC022`, `WeightedSidonBridgeC022`, `WeightedSidonCollisionC022`. Under the same environment run `leanchecker --verbose lemmas.WeightedSidonCollisionC022`. The receipts preserve the exact local commands and compiler pins. Compiled objects are not committed; their hashes identify the objects actually checked.

## Recovered original receipts

After the execution host reconnected, the original bridge compilation receipt, final source-review JSON and final kernel-replay JSON were recovered unchanged. They are archived as `bridge-compile.original.json`, `collision-independent-review.original.json`, and `collision-kernel.original.json`, with byte hashes in `milestone.json`. The original kernel command, timing, exit, complete streams, source hash and object hash match the previously archived observed result exactly; the original review binds the same six source hashes. This is receipt recovery, not an additional verifier execution. The transcript-reconstructed records remain preserved for provenance.
