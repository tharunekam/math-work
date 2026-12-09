# Independent verification of MathOverflow 516934

The two formal results answer the question about chains and the question about the Möbius family. A single explicit coefficient function passes every finite divisibility-chain test, including repetitions, and admits no covariance completion. For the prescribed values \(\mu(n)a^{\omega(n)}\), a positive-definite extension exists exactly for \(0<a\leq 1/2\) in the author's parameter range. [Original question](https://mathoverflow.net/questions/516934) · [Mathematical proof](PAPER.md)

## Formal statement

The frozen chain statement quantifies over every positive chain and all real test coefficients. Divisibility itself orders a positive chain, so the definition permits repeated entries and any starting value. It tests a prospective covariance completion on every finite family of positive integers. The proof fixes the sixty-four cross entries of a sixteen-dimensional principal submatrix and evaluates eight quadratic forms with total \(-32\). This rules out arbitrary completions on the incomparable pairs. [Chain statement](lean/Statement.lean) · [Assembly](lean/Assembly.lean)

The Möbius statement uses Mathlib's Möbius function and count of distinct prime factors at every positive integer. Its group is the direct sum \(\bigoplus_p\mathbb Z\) explicitly specified by the author. The coordinate maps are \(m/n\mapsto (v_p(m)-v_p(n))_p\) and \((e_p)_p\mapsto\prod p^{e_p}\). The statement tests all finite lists and imposes evenness. Taking real parts preserves the prescribed real moments of any complex extension. Conversely, the quadratic form of a real symmetric positive semidefinite matrix on a complex vector is the sum of the quadratic forms on its real and imaginary parts. Thus the real version covers the source's positive-definite extension question. The proved equivalence covers every nonnegative parameter, including the author's interval \((0,1)\). [Möbius statement](lean/MobiusStatement.lean) · [Conjunction](lean/Conclusions.lean)

## Kernel evidence

I checked the downloaded CI5 evidence for commit `f15f73d9b222714cc3405f59cc608a9f818b647e`. Its compiler identifies itself as Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The Mathlib pin is `0df444a360eaa60ab8c11dca51a86af692955474`. The ten module digests match the copied source bytes in the evidence. Each module and the declaration audit has compiler exit zero, empty stderr and zero error diagnostics. The raw module logs contain thirteen warning entries across the chain proof, the Möbius product and the standalone file. [Hosted job](https://github.com/tharunekam/math-work/actions/runs/47407121385/job/145300554193) · [Manifest](evidence/ci5/manifest.json) · [Receipt](evidence/ci5/research-receipt.json)

| Object | SHA-256 in the checked artifact |
|---|---|
| Frozen chain statement | `870605f29a0ad2601725693619f7528171fa0e5ba68787bb2974f345445e5216` |
| Frozen Möbius statement | `818a0331639e7ec76911d9700c56b9c4224a66667ce17406828cb59144a57271` |
| The two conclusions against the frozen statements | `1c544423ae63619ec8d97137b8cb85ca08d1d7707b974a2a8f6c4b749bf406d5` |
| CI5 receipt | `bad1760006d2850d166f1202782c3d52b53e8771529d7254d315d1147ae9aaaa` |

The separately written Möbius proposition imports only the chain statement, which imports Mathlib. The compiler accepts the theorem of the implementation at this independent proposition by definitional equality in `Conclusions.lean`. The conjunction `MO516934.resolvedConclusions` packages that result with `MO516934.fullCounterexample`. I matched the twenty transitive axiom reports to their expected source lines. The full chain theorem, the group extension equivalence, their conjunction and the standalone chain `main` each use only `propext`, `Classical.choice` and `Quot.sound`. [Raw audit](evidence/ci5/audit.messages.jsonl) · [Audit source](evidence/ci5/MO516934Audit.lean)

## Final standalone verification

CI6 checked the combined standalone file and the modular proof at commit `332cc58e7695ab4f24c7968e7282814d9b2d771e`. The standalone file imports Mathlib alone. I compared its contents with the nine modular source bodies. After removing their import lines and renaming the namespace, each body occurs exactly once in the standalone. Its `main` returns both conclusions. The file contains 38,202 bytes and has SHA-256 `0b6cabe4d2a6569b195577952e8b95629d1fed040d063c8f71d5470e38cca2db`. [Standalone proof](lean/FullStandalone.lean) · [Hosted job](https://github.com/tharunekam/math-work/actions/runs/47408084807/job/145303899032)

The checker pins both independent statement hashes listed above. I inspected the downloaded artifact, matched all ten compiled source digests to the manifest, and checked all eleven compiler exits, stderr streams and diagnostic files. The run recorded zero errors and sixteen warnings. The audit checks the modular conjunction and the standalone `main` at exactly `MO516934Statement.FullSourceConclusions`. All twenty transitive axiom reports were present. Both complete proofs list precisely `propext`, `Classical.choice` and `Quot.sound`. The receipt records `full_target_proved: true`, an empty problem list and `canonical_acceptance: false`. Its SHA-256 is `70c5a300473df0980263e57cee1fcc758409d1d09773dfa42be514902cc17b58`. [Raw audit](evidence/ci6/audit.messages.jsonl) · [Audit source](evidence/ci6/MO516934Audit.lean) · [Final receipt](evidence/ci6/research-receipt.json)

## Scope and publication

The paper additionally proves a necessary-and-sufficient criterion for arbitrary coefficient data using the positive monomials on the product of circles. The constant monomial ensures that the contractive extension by Hahn–Banach has norm one and takes the value one at the unit, hence represents a probability measure. Clearing denominators, taking a countable diagonal limit and averaging over Følner sets establishes the equivalence with an initially nonstationary covariance field. I reviewed those analytic arguments in the paper. The Lean conjunction covers the two concrete source questions. The hosted receipt records an independent kernel check and marks canonical registration, official checking and canonical acceptance as false. [Source review](INDEPENDENT_SOURCE_REVIEW.md) · [Public coordination issue](https://github.com/tharunekam/math-work/issues/158)
