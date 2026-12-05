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
