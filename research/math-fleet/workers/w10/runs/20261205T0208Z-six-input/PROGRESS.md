# MO511399, generation six

The open target asks for one positive, distinct coefficient triple and six distinct positive integer inputs. The strongest concrete examples in this run have five. Dujella's Problem 1.5 credits the finite examples and Christopher Sadowski's infinite five-input family. The final theorem for six has no implementation or upstream submission in this packet.

## Lean results

- At source c907dc3b4bd3cd326bc97ddd61e2597c42a2f0ec, MO511399.Three.unbounded proves an unbounded family with fixed inputs 70,87 and third input 126697536n+67963728. Its coefficients are 4489n+2408, 7056n+3785 and 3519376n+1887881. Period.lean supplies the congruence-preserving unit, Three.lean the seed and the factorizations, and Infinite.lean the induction and growth proof. Complete immutable receipt at f6d7a2c90e38a2d3440e1079647df45045c25836, ci-infinite/receipt.json.
- Shape.lean rules out the signed shape (-4,12,23) at all heights. Witness.lean transfers six explicit inputs, an injectivity proof and their exact square roots to the literal upstream target. Its preconditions still need a new six-input example. The original canonical definition is part of the proof target.
- MO511399.Sadowski.unbounded_five in Five.lean credits Sadowski's original family. Lean run 47470072696 compiled the unbounded theorem on source 79f86bd2ce7ffbde2b4fa627a6773ab86eaf5826; the complete first passing artifact is archived under ci-five. The final source at bae4a62af6c1d121dabcbc25325736e283895177 also proves the five-input lower bound using the catalogue’s exact finite product and extended cardinality, with zero diagnostics from all six research sources. The authoritative final receipt is ci-five-clean/receipt.json, run 47470369443. The normalized Pell parameterization, ordering and all five cubic ordinates are explicit.

## Verified searches

| Location | Domain | Outcome |
|---|---|---|
| signature | 6,999 triples, 2≤a<b<c≤24,000, with two marks through 12 | All marks through 10^100. Exactly one five-mark triple, already published. |
| inverse | 2,644 triples, 2≤a≤9, a<b≤60, 24,000<c≤10^12, with two marks through 12 | All marks through 10^60. Fifteen four-mark triples. Both independent coefficient methods agree on 28,776 common systems. |
| incidence | 10≤a≤35, a<b≤85, 24,000<c≤10^11, x≤160 | 633,257,688 incidences. Every one of the 24 triples with three small marks was projected through 10^100. Two have four inputs. |
| regular | c=a+b+abq, 10≤a≤30, a<b≤90, 10^12<c≤10^14, 4≤x≤160 | 160,335,758 models have a small mark in addition to q. All 688 with two small marks have exactly three inputs through 10^80. |
| published | Twelve distinct examples in Dujella's December 3 list including t=9932 | Five on each through 10^250, with all ordinates. |

The compressed raw search ledgers refer to the Python and C++ sources alongside them. The bounds, benchmarks and input restrictions are part of each result. The claims of impossibility for generic sections or special changes of variables in the remaining research papers have their own hypotheses.

The arithmetic study rules out the directed Chebyshev formula at every degree on the positive Sadowski family and all sixty published anchors. The isogeny papers distinguish full-curve rigidity for the twelve published cases from the finite group-element search on thirteen other quotient curves. The square-anchor section papers exclude specific simple formulas and collinear signed-point constructions. The plain-text papers and independent arithmetic receipts are separate from the compiled Lean declarations listed above.

## Publication and continued research

The known five marks should be reused with their credits as test inputs. A verified sixth must satisfy all six exact integer equations on the same coefficient triple. Use Witness.lean and compare against the current canonical type. Run the upstream checker on an isolated, clean submission based on current main. Check for an existing exact filing after any transient error. The four earlier checked PRs numbered 179759, 179310, 177886 and 193210 still required upstream acceptance at the last inspection. A271648 has an actual registration filing under issue 195246. Its original all-size proof was already checked.

Generation six recovered a separate reviewed quartic construction due to the form of Campbell's interpolation. It requires distinct positive integral slopes after normalization, six positive integral inputs and a square origin value. Mixed-sign calibrations only verify the algebra. The historical opposite-side denominator construction is different. A second constructive search closes the previously uncovered small pure two-generator sections of the published family; its actual coefficient range and poles must be read from the finished packet before proposing an extension. Future work must first obtain a live lease and avoid all coverage listed here and in earlier branch checkpoints.

## December 5, 03:30 UTC

The new Lean declaration `MO511399.Contact.no_triple_contact` excludes a real affine triple tangent at any x≥1 for every real slope triple a,b,c≥1. The proof establishes positivity of the curvature numerator directly from the three factors. Check run 47473019552 compiled all seven sources; the full archive is in ci-contact. A separate checker invocation is testing the signed three-translate orbit identity.

The unit-slope census counted 274,390,560 incidences and projected 1,847 qualifying models through 10^100; eight reached five marks and all eight occur in the published table. In a disjoint high-coefficient range every one of 5,466 two-anchor unit-slope completions has two marks through a million. Among the 2,330 with c≤10^18, the larger projection found 1,089 with three marks and 1,241 with two. The 164 nonzero-companion formulas of size five and 920 pure two-generator formulas of sizes 7 to 16 yielded no integral section value for any positive Sadowski parameter.

The full Campbell opposite-side contact analysis excludes extensions of all twelve published mark sets in their original coordinates for every sixth positive integer, all three positive distinct integer slopes, and every rational contact parameter. The geometric argument, interval certificates and independent review are in literature/campbell-sixth and campbell-sixth-review. The finite fixed-j search also checked every permitted input through 10^100 on 20,626 primitive models. Arbitrarily translated six-mark subsets of the 58 outer points reconstructed on the Herrmann–Pethő–Zimmer rank-four model are excluded in the projective-high-rank packet. None of these results settle unrestricted six.

Current canonical main ad998dbc474cac63701ddb9cdae9335b68af5207 retains the original MO511399 statement and lacks all four outstanding direct full proofs. The three earlier proposed shortening files retain their incumbent bytes. PRs 179759, 179310, 177886 and 193210 are open; none has a failed check or inline review comment. Issue 195246 has no maintainer response. Direct filing requires a verified full root.

Work in flight has separate immutable triggers. Pure sections use run 47471176480, the chord obstruction uses 47473467632, and the census over first slopes 2 through 33 uses 47473568761. The superseded initial census job was rejected before checkout because the artifact publisher was referenced by tag. The active run pins the action to the exact revision used by the successful seven-source Lean check.

## December 5, 03:48 UTC

Both computational matrices have finished and their complete binary artifacts are in the worker branch. Pure shells 17–20 give 592 more nonpolynomial charts and 18,517 independent finite-specialization comparisons, with no poles or integral values. The 32-first-slope census counts 12,751,465,240 incidences. All 3,734 retained triples were projected through 10^100, finding exactly two published fives, 113 fours and 3,619 threes. The clean eighth Lean source, Orbit.lean, verifies the conditional orbit identity and rules out three positive marked inputs from the specified order-three chord equations. Its receipt and full logs are in ci-orbit-clean; every research source completed without a warning.

Changing one coefficient arbitrarily up to 10^200 on any of the twelve published models cannot preserve any four of its five original inputs unless the original coefficient is restored. The analogous three-mark test through 10^32 produces two alternatives, each with only three marks through 10^160. Four-mark replacements on the 228 other selected models and exact mark transpositions on 3,664 models have independent finite records. The triple (6,11,391) was recovered during transposition; its four marks had already appeared in an older fleet ledger.

The fixed-(1,8) study covers both positive Pell orbits. Exactly one extra below ten million was detected among 128 selected parameters: the published mark 666 at t=3771. All 21 parameter models with c≤10^18 were separately projected to 10^160. Nine explicit strong-pair specializations are closed for every odd multiple in the particular six-designated-mark construction. An argument attempting to vary both the parameter and odd multiple remains provisional and does not establish a global exclusion. The other 12-j and higher-section results each have their own scope in the corresponding manifest.

The publication audit at canonical b0bbcac4242c16bde5fa7f9d530eedf5fd5f2c5a covered 50 ready entries and the earlier exact-PR and ledger paths. It found no unfiled verified full solution or newly landed fleet proof requiring a completion update. At 03:37 the publication automation independently followed its W10 fallback instructions, observed the active lease and avoided overlapping writes. Its three existing publication priorities remain in force.
