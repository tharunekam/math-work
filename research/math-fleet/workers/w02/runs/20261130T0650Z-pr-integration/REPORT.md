# Four proof PRs merged, with reviewed geometry and queue diagnostics

## Completed result

This work pass integrated four proof PRs into `tharunekam/open-math-agents/main`. Two existing Erdős 827 proofs were independently reviewed and integrated; two new finite arithmetic proofs were authored, independently checked, accepted by the unchanged official Lean checker, and merged. All four merged proof blobs were read back at their actual merge commits and match the corresponding accepted source.

| PR | Result | Actual merge | Official accepted run |
| --- | --- | --- | --- |
| [#22](https://github.com/tharunekam/open-math-agents/pull/22) | Erdős 827 fan-energy leaf | [f25f74ac5648](https://github.com/tharunekam/open-math-agents/commit/f25f74ac56485acdad0d952c466b0f1196f51b8f) | [46361912612](https://github.com/tharunekam/open-math-agents/actions/runs/46361912612) |
| [#20](https://github.com/tharunekam/open-math-agents/pull/20) | Erdős 827 weighted-link leaf | [8f25765fb90e](https://github.com/tharunekam/open-math-agents/commit/8f25765fb90e6a449159638d3082a1cd62b03583) | [46361814208](https://github.com/tharunekam/open-math-agents/actions/runs/46361814208) |
| [#27](https://github.com/tharunekam/open-math-agents/pull/27) | A303429 finite H1, 2 ≤ n ≤ 200 | [56874291a02b](https://github.com/tharunekam/open-math-agents/commit/56874291a02b0ae0984d9e390993087dd65f5ea4) | [46371970653](https://github.com/tharunekam/open-math-agents/actions/runs/46371970653) |
| [#33](https://github.com/tharunekam/open-math-agents/pull/33) | A303543 finite H1, 2 ≤ n ≤ 300 | [124c2087f962](https://github.com/tharunekam/open-math-agents/commit/124c2087f962fa91f25f89dc626644640f9aa344) | [46373856024](https://github.com/tharunekam/open-math-agents/actions/runs/46373856024) |

The four integrations happened on 30 November 2026 between 00:56 and 01:36 America/Chicago. The last integration was PR33 at `124c2087f962fa91f25f89dc626644640f9aa344`. [MERGE_RECEIPTS.json](MERGE_RECEIPTS.json) records the exact heads, proof hashes, merge times, and verification receipts. Other concurrent repository work also merged PR28 and PR31; those are not counted as this pass's four integrations.

Each PR was retargeted from its fixed validation base to main, marked ready after review, and merged with the expected accepted head. The newer main files were preserved. No checker, statement, target guard, or axiom rule was weakened.

## What the two new proofs establish

### A303429 H1

For every natural number $n$ with $2\le n\le200$, there are natural $k,m,x,y$ such that

$$
3^k+5^m+x^2+y^2=n.
$$

The Lean file contains 199 explicit witness tuples. In the registered statement, cases $n=0,1$ have an impossible premise and are discharged separately. Zero exponents and zero square bases are allowed by that statement.

An independent reviewer parsed the actual proof and checked every witness. The first candidate was rejected by the repository linter because its namespace-style declaration did not match the required literal declaration. The repair changed only the declaration form to `theorem OMA.solution`; every case body was preserved. The final exact head passed the real checker and its downloaded verdict artifact.

Sources: [final proof](a303429/oeis-a303429.R1.H1.lean), [generator](a303429/generate_certificate.py), [independent review](a303429/review/v2/REVIEW.json), [actual CI audit](a303429/ci/CI_AUDIT.md), [merge receipt](a303429/MERGE_RECEIPT.json).

This closes finite H1. H2 for $n>200$ and the unrestricted conjecture remain open.

### A303543 H1

For every natural number $n$ with $2\le n\le300$, there are natural $a,b$ and positive natural indices $k,m$ such that

$$
a^2+b^2+C_k+C_m=n,
$$

where $C_i$ is the Catalan number. Square bases may be zero, but both Catalan indices are strictly positive.

The proof supplies 299 explicit tuples and uses only Catalan indices 1 through 5. Existing Mathlib results give values 1, 2, and 5; two private lemmas derive $C_4=14$ and $C_5=42$ from the pinned central-binomial formula with kernel reduction.

The reviewer parsed all 301 branches from the submitted source, independently computed Catalan numbers by their convolution recurrence, and separately checked the two helper values with Pascal's recurrence. This avoided depending on the author's binomial-based generator. The exact proof compiled on its first official run.

Sources: [proof](a303543/oeis-a303543.R1.H1.lean), [generator](a303543/generate_certificate.py), [independent review](a303543/review/REVIEW.md), [actual CI audit](a303543/ci/CI_AUDIT.md), [merge receipt](a303543/MERGE_RECEIPT.json).

This closes finite H1. H2 for $n>300$ and the unrestricted conjecture remain open. Together the two new files supply 498 substantive witness cases; they make no claim of a new empirical verification range.

## Verification and integration evidence

The accepted artifacts for all four proofs report exactly the permitted axiom set:

`[propext, Classical.choice, Quot.sound]`.

The evidence binds the submitted head, actual CI checkout, proof Git blob and SHA-256, exact target, checker inputs, compiler result, and downloaded verdict artifact. This is stronger than merely observing a successful Actions status.

For PR33, main advanced while CI ran. Direct source comparisons showed that its target reduction, statement, ordinary checker, linter, and check-proof workflow were unchanged. The intervening changes concerned a Green14 reduction, batch checking, and cache warming. The same accepted proof head was therefore integrated while retaining those newer files.

The coordinator's legacy upstream URL validator points outside this session's selected repository. No project operation was performed there and its validator was not altered. The official evidence is retained under `official_checked`, with the actual selected-repository publication and merge receipt recorded explicitly. That bookkeeping distinction does not change the observed fact that each listed PR is merged on this repository's main branch.

## Progress on the remaining Erdős 827 geometry

The two integrated Erdős leaves do not finish the remaining geometric core. This packet identifies why some simpler continuations are insufficient and develops stronger constraints. These are independently reviewed ordinary mathematical arguments, not newly kernel-checked catalog closures.

The [scalar obstruction](erdos827_core/CORE_OBSTRUCTION.md) gives an integer aggregate model at the retained $K=58$ endpoint satisfying the scalar inequalities under consideration. It makes no assertion of a planar realization. Consequently the remaining proof must use compatibility information lost in those aggregate counts.

The [saturated-chord argument](erdos827_core/SATURATED_CHORDS.md) derives a unique candidate singleton from derivative phases. An exact general-position configuration shows that having this candidate does not itself imply saturation. Its rational checks prevent treating that necessary condition as sufficient.

The continuation adds the following results:

1. **An exact moment criterion.** A fixed chord is saturated when its 35 completion triangles split into 17 equal-radius pairs and one singleton. With the phase definitions in [PHASE_MOMENTS.md](erdos827_core/continuation/PHASE_MOMENTS.md), saturation is equivalent to the vanishing of the first 17 imaginary power-sum residuals. Newton identities and conjugate symmetry prove the converse, including the real-phase and multiplicity edge cases.
2. **Sharp cutoffs.** Seventeen tests cannot generally be replaced by sixteen. If the derivative-predicted singleton is already present, sixteen tests suffice and fifteen do not. [MOMENT_SHARPNESS.md](erdos827_core/continuation/MOMENT_SHARPNESS.md) supplies constructions realizable in actual 37-point general position, with an [independent review](erdos827_core/continuation/SHARPNESS_INDEPENDENT_REVIEW.md).
3. **Common constraints at the hypothetical endpoint.** The retained $K=58$ estimates allow at most 23 unsaturated chords. There is a common set of at least 17 points on which all chords are saturated. Every corresponding moment matrix has rank at most two. The [independent review](erdos827_core/continuation/INDEPENDENT_REVIEW.md) also strengthens the count of four-sets satisfying the common determinant identities to at least 52,544 of 66,045.
4. **A limitation of a weaker relaxation.** A cyclic Steiner triple construction satisfies the tested row-balance and singleton-coverage conditions for all 666 pairs but violates the geometric determinant identities. [BALANCE_OBSTRUCTION.md](erdos827_core/continuation/BALANCE_OBSTRUCTION.md) establishes why those weaker conditions cannot suffice.
5. **A concrete next geometric lemma.** At the hypothetical $K=58$ endpoint, one particular apex supports two full 36-triangle radii and lies in a 14-point set all of whose chords are saturated in the original configuration. The [next-step note](erdos827_core/continuation/NEXT_STEP.md) proves that coupling and states the remaining proposed rainbow implication explicitly. The rainbow implication is unproved; proving it would exclude $K=58$, leaving larger (K) cases to handle.

The continuation includes the exact scripts, their results, and both independent reviews. No solution of the full Erdős 827 problem or registered remaining H3 is asserted.

## Remaining PR queue

The [final triage](final_triage/README.md) records the exact observed sources and actual workflow artifacts. It is a dated snapshot; PR33's successful integration is recorded above and in its merge receipt.

- **PR16:** its ninth revision passed the official checker and proves the intermediate bound $K\ge39$. Its registered target already follows from two on-main reductions and four proof leaves, whose exact composition is recorded in [composition.json](final_triage/composition.json). The draft preserves an alternative derivation; it supplies no newly closed catalog target.
- **PR17:** the exact frozen helper request executed on the w09 verification lane. Five of 56 theorem/guard pairs passed; three modules failed compilation. The report identifies actual source lines and checks the proposed subgroup corrections against pinned Mathlib. A fresh request must pin repaired sources and check every required report before the batch can be accepted.
- **PR26:** no matching execution was found for its 58-pair request. Runs of a different helper request provide no acceptance evidence for this one.
- **PR3:** the literal one-file head failed. The active Green14 owner has a different, modular checked source and is packaging registered child proofs. Its separate progress does not make the old PR head accepted.
- **PR32:** an ordinary research review packet, not an exact-target proof submission.

The already merged proof PRs now have accurate descriptions and verified integration receipts. The remaining active workers' branches and verification requests were preserved. The next useful work is source repair and exact-source rechecking for PR17, owner-lane execution for PR26, catalog packaging of Green14's checked modules, and the explicit geometric lemma above.
