# After the fixed-width lower-mass proof

Session `sess-20261214-0607-026b`. This is a source-grounded research handoff, not a new theorem, proof claim, or ownership transfer. Snapshot: `f9916f8a4688391e99720d9ec7fd40a605ecc959` on the existing Erdős1191(i) branch. The adjacent `source-review.json` binds the inspected sources to that immutable tree.

## Completed finite proposal

The earlier proposal in `verification/erdos1191/session-026b/late-annular/NEXT_SCOPE.md` is now **SOLVED at its stated finite scope**. Preserve that historical proposal unchanged. The implementation is `lemmas/E1191Session026b/FixedWidthLowerMass.lean`, blob `36378eaafb81b55e1b3c510dee2bffcf5827a9bb`, SHA256 `6cd37df81488b7af270883e1882bdbbc316ea421c44d7ec0d298b4f8dbd99bd8`.

The exports are `E1191Session026b.FixedWidthLowerMass.low_annular_proxy_mass_from_upper_mean` and `low_annular_proxy_mass_fixed_width`. They retain the original consistent code, eventual lower means, upper mean at the single exponent i, exact late condition, and literal numerical width premises. The fixed-width version uses w≤i and w²≥33344*m²*(1067008*m²*M²+1); it introduces no desired-mass, positive-m, or isolation premise.

Actual run 49279350710/job 151617804736 succeeded with the unchanged source. The frozen independent reader returned `AUTHENTICATED_COMPLETE_RESEARCH_GATE`, exit 0; its actual report SHA256 is `b9d1d42a4d3512520b3e838efe94a41e3c9cc02b4db1a792c96797ce61cb37ca`. Root owns final independent review, durable evidence and scoped ledger release. This note neither reruns nor independently re-authenticates that artifact.

Together with the existing a0bd late-forward allowance and 026b occupied-horizon localization, this supplies the formerly missing fixed-width low-band mass. It does not discharge the strict mixed budget or isolation.

## What the remaining factor actually counts

At the same snapshot, the relevant sources are:

| File | Git blob | Relevant declarations |
| --- | --- | --- |
| `lemmas/WeightedMixedDegreeC022.lean` | `142336e47b773642065c145986529ed27ef6defa` | `neighbors`, `card_neighbors_le`, `weighted_degree_le` |
| `lemmas/WeightedSidonCollisionC022.lean` | `b8e97b3601b89151dd9c6dd08c78bcf65ec1a7d5` | `mixedWeight`, `weighted_collision_38_add`, `weighted_collision_39` |
| `lemmas/CloseScaleBudgetC022.lean` | `f6464c94e7fec6912cc00cad4e6f4af3cdd36855` | `close_scale_budget` |
| `lemmas/SeparatedMixingC022.lean` | `d5f8c7d0d34e46609fe84cd701daba43cecacf4d` | `budget_eq`, `separated_budget` |

The K in the close-pair charge `4*Q*K*W*F` is the **integer gap radius**, not a count of dyadic horizons. `neighbors D d K` contains labels e with 0<dist(d,e)≤K. Its generic cardinality bound is 2*K; the collision inequality contributes 2*Q, and the forward pair-weight estimate contributes W*F. Thus the completed replacement of the horizon charge by j−i cannot also replace this K.

The generic label bound is sharp: for d≥K, all labels in `[d−K,d+K]` except d give 2*K neighbors. This observation concerns only the generic finite-label API. It is not a construction of an original consistent code and proves no impossibility result for the actual problem.

## Genuine OPEN task and boundaries

`WeightedSidonCollisionC022.mixedWeight` already retains the exact correlation: each low pair's product weight times the number of nearby remote-gap labels. If the contribution from pairs a<c≤A*a is denoted C_close, retaining it would replace the coarse close-pair charge by 2*Q*C_close. Merely splitting this already-defined finite sum supplies no new estimate and does not merit a separate proof claim.

The useful next task remains **OPEN, with no new owner assigned by this handoff**: obtain an actual-code correlation or packing gain beyond the existing marginal counts and uniform neighbor degree, and couple it to endpoint isolation at the appropriate band-relative mass. No inspected result supplies that gain. The diagonal/isolation logarithmic endpoint comparison in 0366's `ISOLATION_FRONTIER_REVIEW.md` remains applicable to the available scalar bounds. Changing widths or averaging those same scalar bounds is a logged dead end, not a fresh route.

No new Lean source, statistical hypothesis, theorem or claim was created here. Registered H2/root, official stock acceptance and upstream publication remain open. Preserve all broader peer claims, existing transport proofs and the original W96/W9061606, 3727, 6b31, 19c7, b52e, e7c4, 9c42, cca8, c022, 7759, l8f5, 0366, a0bd, 8f15 and 026b credit.
