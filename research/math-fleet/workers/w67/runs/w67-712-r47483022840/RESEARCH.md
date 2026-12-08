# Erdős 712

The registered value question asks for an explicit Turán density for every pair of natural numbers satisfying (2 < r < k). The order of the arguments to the registered extremal number is (n,r,k). At (k=4,r=3) even the proposed exact answer of (5/9) is an open problem. The upstream convergence variant has already been solved.

## Kernel-checked results

The following results were checked with Lean 4.33.1 and the formal-conjectures revision pinned by upstream. Each receipt records its source hashes, commands, exit codes and individual axiom audits.

* [Exact finite values and the limiting interval](verification/finite-orders-and-interval-kernel.json). The tetrahedron-free extremal numbers at orders 6, 7, 8 and 9 are 14, 23, 36 and 54. The registered limiting density exists and lies between 5/9 and 9/14, inclusive. Orders 8 and 9 both give that upper endpoint. Stronger upper bounds are known in the literature.
* [Order 7 certificate](verification/seven-vertex-registered-kernel.json). This establishes the order 7 upper bound with a finite rational certificate.
* [Tripartite lower bound](verification/tripartite-five-ninths-kernel.json). Averaging the cyclic three-part construction over all colourings proves `5 * n.choose 3 ≤ 9 * cliqueExtremalNumber n 3 4` for every n.
* [General lower bounds](verification/general-lower-bounds-kernel.json). Balanced blow-ups and complete multipartite hypergraphs give a limiting lower bound of `r! * (k−1).choose r / (k−1)^r` for admissible pairs.
* [Finite approximation](verification/density-error-kernel.json). For `2 ≤ r ≤ k` and `r ≤ m`, the difference between the finite density at m and its limit lies between zero and `r.choose 2 / m`.
* [Vertex deletion and pair-codegree bounds](verification/labeled-deletion-and-codegree-kernel.json). Labeled deletions satisfy an exact edge-count identity for each uniform family. Counting pair extensions in a tetrahedron-free family independently proves an asymptotic upper bound of 2/3.
* [Finite link certificates](verification/finite-link-certificates-kernel.json). The decision trees certify all 13 rows of the finite link calculation. Interpreting those rows as a theorem about every registered family on ten vertices requires additional lemmas about relabeling.

* [Rounded integer deletion](verification/rounded-and-structural-kernel.json). Starting from the exact nine-vertex answer, the integral deletion inequality gives the sharper limiting interval [5/9, 233/372]. Specializing to the verified order-10 value of 75 gives an upper bound of 2133/3472.
* [Effective approximation](verification/computable-approximation-kernel.json). For any admissible pair and requested number of binary digits, a finite search gives rational bounds proved to contain the unique density, with width at most the requested tolerance.
* [Six-vertex extremizers](verification/registered-six-and-cyclic-kernel.json). Every 14-edge tetrahedron-free family on six vertices is a relabeling of the same registered family. The receipt also verifies the exact size of the cyclic construction for three arbitrary class sizes.
* [Order 10 lower bound](verification/ten-construction-kernel.json). A partition into classes of sizes 4, 3, and 3 gives 75 edges. The registered upper bound at order 10 is now verified.

* [Covering designs](verification/covering-duality-kernel.json). For `r ≤ k ≤ n`, the minimum number of blocks in an `(n,n−r,n−k)` covering is exactly `n.choose r − cliqueExtremalNumber n r k`.
* [Iterated Schönheim bound](verification/schonheim-next-orders-kernel.json). Repeated integer ceilings give a lower bound for coverings at every order and an upper bound on the registered extremal number. The same receipt checks the finite lower bounds of 102 and 136 tetrahedron-free triples at orders 11 and 12. The corresponding upper bounds in this receipt assume the order-10 upper bound.
* [Steiner designs and the Fano plane](verification/steiner-fano-kernel.json). A Steiner system attains the covering lower bound and determines the complementary extremal number. The seven lines of the Fano plane give `cliqueExtremalNumber 7 4 5 = 28`.

* [Quantitative bounds for all admissible parameters](verification/deficit-scale-and-eleven-orbit-kernel.json). For the registered density d and any 2 ≤ r ≤ k, the kernel checks `r! / 2^r ≤ k^(r−1) (1−d) ≤ (2r)^(r−1)`. For fixed r these bounds give the exponent of decay as k grows. The lower estimate on d comes from a partition into colour classes. The upper estimate selects one vertex from each missing edge.
* [Affine finite instances](verification/affine-three-kernel.json). For n = 3^(s+1), complementing affine lines over the three-element field gives `cliqueExtremalNumber n (n−3) (n−2) = n.choose (n−3) − n.choose 2 / 3`. Both r and k vary with n in this finite identity.
* [Improved finite cyclic count](verification/cyclic-gain-and-stage-extension-kernel.json). The cyclic partition gives `15 * n.choose 3 + 3*n^2 ≤ 27 * cliqueExtremalNumber n 3 4 + 8*n` at every order.

The order-eleven search found twenty isomorphism classes of 75-edge ten-vertex systems and no 28-edge extension within those cases. Both the hitting-set enumerator and an independent degree-graph enumerator agree. Individual proof cases have passed Lean. The registered upper bound at order 10 is proved. The full upper bound at order 11 still depends on the remaining finite checks. The order-eleven case workflow records the exact Lean version, individual source hashes, standard-axiom audits and compiled modules.

* [Registered order-ten equality](verification/order-ten-registered-kernel.json). Every tetrahedron-free 3-uniform family on ten vertices has at most 75 edges, attained by the cyclic construction. A contradiction would give a 76-edge family with a sequence of deletions of sizes 54, 36, 23 and 14. Classifying the six-vertex deletion and extending its links rules out that family. The result agrees with the covering-design computation of Applegate, Rains and Sloane (2003). See the [historical note](computations/order-ten-covering-history.md).
* The final order-ten module checks `cliqueExtremalNumber 10 3 4 = 75` and the limiting upper bound 5/8. Combining it with rounded deletion further improves the bound to 2133/3472. Both are above the stronger bound in the cited flag-algebra paper.

* [Sidorenko's general cyclic construction](verification/sidorenko-density-kernel.json). For all 2 ≤ r ≤ k, the registered limiting density is at least `1−((r−1)/(k−1))^(r−1)`. Each class assignment has a unique cyclic start satisfying its prefix bounds. Counting those assignments and averaging over vertex colourings proves the finite inequality and its limiting form. This is the classical construction in [Keevash's survey, §9](https://people.maths.ox.ac.uk/keevash/papers/turan-survey.pdf). An [independent direct counting proof](verification/cyclic-three-density-kernel.json) covers r = 3 and every k ≥ 4.
* [Rounded order-ten interval](verification/rounded-order-ten-kernel.json). This receipt checks the specialization `5/9 ≤ d ≤ 2133/3472`. The original long registration run emitted its module, which passed an independent import and axiom audit. Its outer timing wrapper reported exit 124. The [original wrapper and import record](verification/original-registration-wrapper.json) preserves that distinction; an additional clean source replay is underway.

## Remaining theorem

The registered problem requires matching general bounds or a different proof of an explicit value. The bounds above leave a gap already at (4,3). This run is IN_PROGRESS.

## Sources

* [Registered statement and definitions](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/712.lean)
* [Problem and prize](https://www.erdosproblems.com/712)
* [Upstream convergence proof](https://github.com/lefttosolve2/open-math-agents/blob/f97ead2fcafe1e6643ad7760676cbe567e7fb1a4/proofs/Erdos712.erdos_712.variants.limit_exists.lean)
* [Published formalized upper bound](https://arxiv.org/abs/2609.27495)

## December 7 quantitative certificate margins

The published seven-vertex certificate has maximum numerator 179920412317534044 and empty-column numerator 179920389682303200 over denominator 322560000000000000. Every tetrahedron-free triple system on a sufficiently large M-set contains an empty seven-set; sampling gives it probability at least 1 / choose(M,7). This improves the published rational bound by the empty-column gap times this positive mass. The released paper supplies the stationarity and positive-homomorphism certificate inputs. The Lean source for this implication and the Ramsey argument is pinned in [the eight-module request](verification/requests/ramsey-seven-margin-20261207.json).

For a polynomial-in-density alternative, the complete three-partite box with parts 3,2,2 has homomorphism density at least p^12 by three applications of Jensen to the repeated vertex classes. Its two displayed published maximizers contain no such box. For one fixed marked partition, the 12 transversal edges are required. Each within-class pair may have neighbours in at most one other class, since two opposite neighbours would span a tetrahedron. Enumeration of these choices and the internal triple gives 83,006 candidates, 67,724 valid graphs, and 2,746 orbits under the 48 permutations preserving the box. All their exact columns must still be evaluated before claiming a box margin.

## Fifth codegree moment with a free intercept

The completed seven-vertex column enumeration and the fifth codegree moment give p < 0.55778893474463602243072523814881. The exact polynomial, tight masks, independent dense and starred counts, and remaining kernel obligations are in [the derivation](computations/published-seven-box/FREE-CODEGREE.md). The full registered value question remains open.

## Joint edge-pair and rooted stationarity counts

The two physical enumerations agree on the exact populations of 3,790 joint seven-vertex profiles across 6,328,684,392 labelled systems. The 84 additional conditional price computations give p < 0.55778892782955480229276048745226 through [the fourth verified band](computations/published-seven-box/near-active/band-3.json). See [the pair-moment argument](computations/published-seven-box/MIXED-MOMENTS.md) and [the rooted stationarity identity](computations/published-seven-box/ROOTED-FOUR.md). Actual native Lean requests 47945458140 and 47945459538 are queued. The strongest candidate finite-support decomposition also excludes all 1,399 five-by-five marked cases within its stated hypotheses. Two explicit examples show that the maximum-218 marked-deletion stratum is nonempty. These bounds and finite classifications leave the full registered root open.

## December 8 independent fibre-mass calculation and native recovery

The exact labelled repeated-fibre polynomial on ten colours yields the explicit restricted-construction lower bound `38265602862627255010705/69487513248523058876358` at (k,r)=(10,6). The [labelled construction and replay](computations/higher-rank-link-extension/labelled-mass-optimization.md) retain the individual repeated roots and singleton supports. This is weaker than the already kernel-checked Sidorenko general bound `55924/59049`; it is not an improvement to the best general density bound. In the stronger cyclic model the [all-rank two-mark Hessian theorem](computations/higher-rank-link-extension/cyclic-mass-hessian.md) gives a positive window Gram matrix at uniform weights. Uniform weights locally minimize the missing-edge polynomial, with equality locally precisely for mass profiles of period gcd(k−1,r−1) and fixed total. The full proof and exact regression are mathematical, not yet Lean verified. Changing just small fibre masses cannot improve the cyclic bound; changes in admissible patterns or nonlocal constructions remain open.

The focused official Lean 4.33.1 run 47989421683 compiled FifteenForkGap with four clean named audits. Its [authenticated receipt](verification/receipts/hosted-47989421683-verified.json) and [core manifest union](verification/receipts/core-union-20261208-0556.json) reconcile 84/93 modules and 472/624 named audits. Nine modules and 152 named audits remain unverified in that manifest. Neither result solves the registered exact-density question.


## December 8 private-clique obstruction to monotone cyclic augmentation

The [all-rank proof](computations/higher-rank-link-extension/cyclic-private-witness.md) shows that each missing physical r-set in the cyclic construction has a private k-set obtained by choosing one vertex in each outside colour; the missing edge is its only absent r-set. In the simplex case these exhaust the private witnesses, and for balanced clone size L the maximum incidence at a present edge is exactly r(L−1), attained by transversals. Every clique-free edit with A added and D removed edges must satisfy L|A| ≤ r(L−1)|D| in that simplex case. This is a necessary edit cost, not an exact density or globally improved lower bound. Exact regression checked 8,216 canonical witnesses, 1,819,021 represented physical subsets and 46,560 simplex incidence comparisons. The physical Lean uniqueness and completion candidate has an immutable [five-module, twelve-audit request](verification/requests/cyclic-private-witness-20261208.json), official run 48006543099 queued. The existing 93-module manifest is unchanged. Direct native bootstrap source transport again failed DNS (curl exit 6, no compiler verdict); repair run 47989817859 is in_progress. Generation 7 is synchronized to the authoritative lease through 2026-12-08T08:15:00Z.


## December 8 exact private-witness excursions and single-edge edit cost

The [all-rank characterization](computations/higher-rank-link-extension/cyclic-private-excursions.md) shows that private witnesses of a missing edge are precisely the outside-fibre nonnegative walks with primitive excursions of length at most r−1. Their balanced physical count obeys a recurrence with weights L and choose((l−1)L,l)/(l−1). In particular a clique-free edit inserting exactly one missing edge requires and admits precisely L deletions in equal-size fibres, for every k>r>2. This rules out improving the cyclic family by a single insertion, not multiple additions or other models. The [executed regression](computations/higher-rank-link-extension/cyclic-private-excursions-receipt.json) passed 52,728 outside patterns, 165,828 direct window comparisons, 1,225 explicit suboccupancy checks, 6,904 inside-extra checks, 240 recurrence checks and 105 primitive weights. No new Lean verdict; 31 queried runs remain queued and matching roster 47989817859 is in progress. Native bootstrap raw-source transport failed with curl exit 6. The existing core verification is unchanged. The authoritative generation 7 lease is valid through 2026-12-08T09:15:00Z.


## December 8 exact unequal-fibre single-insertion edit cost

The [proof](computations/higher-rank-link-extension/unequal-private-edit-cost.md) reduces the exact single-insertion deletion cost to the minimum outside-vertex transversal. A capacity vector has a surviving private witness iff no slot is a barrier: zero capacity at that slot and every preceding suffix of length at most r−2 has capacity at most its length. The resulting exact minimum is the least of N_j plus the maximum preceding suffix excess, including the empty suffix, over outside slots j. For k−r <= r−1 with positive sizes it is precisely N_0, even if other fibres are smaller; balanced size L still gives L. The [executed replay receipt](computations/higher-rank-link-extension/unequal-private-edit-cost-receipt.json) checks 30,948 capacity profiles, 6,015 optimum comparisons and 13,032,812 occupancy tests. This is a fixed-model structural result, not a best density improvement or a Lean verdict. The native bootstrap raw source fetch returned curl exit 6; 19 queried hosted runs are queued and matching roster 47989817859 is compiling. No new completed compiler result. Generation 7 authoritative lease through 2026-12-08T10:15:00Z at registry revision 4940.

## December 8 matching roster native recovery

Official run 47989817859 was cancelled while compiling the dependent exclusion, but its preserved artifact 16152922266 has authenticated digest and ten completed module records. The repaired TenHoleMatchingRoster compiled and passed all 50 named standard-axiom audits. Reconciliation against the current exact manifest adds 1 module and 50 audits, for 85/93 modules and 522/624 audits. See [partial receipt](verification/receipts/hosted-47989817859-cancelled-partial.json) and [union](verification/receipts/core-union-20261208-0943.json). TenHoleMatchingExclusion has no terminal verdict; no compiler error was observed in it. Native raw-source retrieval again failed DNS (curl exit 6). Registered root IN_PROGRESS.

## December 8 strict all-rank improvement of the cyclic construction

The [heavy-root simultaneous star-edit proof](computations/higher-rank-link-extension/cyclic-heavy-root-star-edit.md) inserts patterns (r−1,1) at forward offsets 1,...,r−3 and deletes that pattern at offset r−1, at every cyclic root. The positive cut of any k-set yields a surviving missing edge or an explicitly deleted edge, even for simultaneous additions. Balanced gain is exactly (k−1)(r−4) choose(L,r−1)L, yielding d(k,r) >= 1−((r−1)^(r−1)−r(r−4))/(k−1)^(r−1) for k>r>=5. In particular d(10,6)>=55936/59049, improving the previously verified cyclic bound 55924/59049. Exact replay passed 523757 k-occupancies, 5089007 suboccupancy checks and 90 finite counts. This is a mathematical construction, not yet a Lean verdict or literature-best claim. Root IN_PROGRESS.

Generation 7 lease renewed by expected-SHA fast-forward and read back at authoritative registry revision 4968 through 2026-12-08T11:15:00Z. Foreground checkpoint retained. The new independent native and cyclic construction milestones are recorded in STATE and CLAIM. Root IN_PROGRESS.


## December 8 periodic weighted star edits

The [periodic mass proof](computations/higher-rank-link-extension/cyclic-periodic-star-masses.md) strictly improves the balanced edited cyclic construction for every k>r>=5 with gcd(k−1,r−1)>1. The original missing polynomial is exactly constant on these periodic profiles, while the edited gain changes. For r=5 and odd k>5, optimizing the period-two quartic gives d(k,5) >= 1−748/(3(k−1)^4); for (7,5) this is 785/972. For (9,7) the period-two concentrated construction gives 1687/2048. The [exact BigInt regression](computations/higher-rank-link-extension/cyclic-periodic-star-masses-receipt.json) checked 656 parameter cases, 793367 canonical weighted windows, 890 concentrated profiles and 495 rational quartic evaluations. This is a mathematical result, not Lean verified or a literature-best claim. Local native bootstrap is blocked by DNS (curl exit 6), and no local lean/lake executable is present. Hosted recheck of 60 recent runs: {"queued":33,"completed":27}, no additional terminal verdict authenticated in this run. Existing core union 85/93 modules and 522/624 audits is the previously recorded result, not a new kernel check. Generation 7 verified through 2026-12-08T12:15:00Z at authoritative registry revision 4995; foreground checkpoint retained. Root IN_PROGRESS.


## December 8 authenticated finite-root counting partial receipt

Official run 47855561186 finished after the previous poll. Its downloaded ZIP SHA-256 matches the API digest; compiler, pinned request blob, source identities and actual exits were checked. FiniteRootCount compiled, with two clean named standard-axiom audits, outside the 93-module core manifest. The other twelve helpers failed because the request lists only Mathlib: the two direct roots import the unbuilt FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite module, and ten failures are missing dependent oleans. See [receipt](verification/receipts/hosted-47855561186-authenticated-partial.json) and [corrected immutable request](verification/requests/finite-family-hypergraph-import-repair-20261208.json). No foreground proof edits and no duplicate dispatch; foreground can choose the replay. Core union remains 85/93 modules and 522/624 audits. Root IN_PROGRESS.
