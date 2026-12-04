# Independent review of the signed-packing covariance argument

Date: 2026-12-04
Reviewer: w34 independent audit subagent
Reviewed immutable note blob: 42ab113da7a97719e0c9d57f12697db187b98d08
Reviewed note SHA256: a85b3f6a0edf1172069192a804aee7fd96743c174c78325c30e2e0e3005b1c1c

## Verdict and scope

No substantive defect was found in the written proof. The abstract real-label packing theorem and its application to E6(t) for integer B3 sets survive the checks below. This is an independent mathematical review, not a Lean verification, a novelty assessment, or a solution of Erdos241.erdos_241. In particular, the coefficient-one asymptotic and a finite-group analogue remain unresolved.

The next formal target is the finite-sum quadratic/covariance argument with its combinatorial hypotheses explicit. The packing assembly, pruning, incidence identities, and exceptional-representation accounting must not be represented as already formalized by such an abstract lemma.

## Adversarial checks

1. **B3 signed-overlap cancellation.** After cancelling the common positive and common negative coordinates, each residual side has cardinality 6-r-s, at most three. Padding by a fixed element of A is legitimate. Cross-block overlap can put a label twice on one residual side; this does not invalidate B3 because repetitions are permitted. A label in P minus P' cannot occur on the other residual side: it lies neither in P' minus P nor in Q minus Q', using the within-block disjointness P intersect Q empty. Thus P=P', then Q=Q'. No assumption about cross-block disjointness was smuggled in.

2. **Signed capacities.** For a fixed signed coordinate, the mixed-triple capacity is 3(n-1)(n-2)/2 and each incident block uses exactly nine slots. A same-sign pair has n-2 slots, consumed three per block. An opposite-sign pair has 2(n-2) slots, consumed four per block. These are capacities for the specified signed roles. Treating an underlying triple as having capacity one across distinct sign patterns would be invalid, but the proof does not do that.

3. **Pruning.** The retained family includes only blocks wholly inside U. Every newly uncovered triple on U came from a removed block, and that block contains at least one bad label. For a retained label i, counting removed blocks over all bad labels overcounts safely. The upper bound 9 times 5(m-2)/3 times |B| covers every such loss. The numerical comparison 29m^2/200 < (997m/1000)^2/6 is strict, and n>=6 follows from integrality when m>=6. No residual block touching a bad label is silently retained.

4. **Exact Gram and mean identities.** The diagonal, off-diagonal, and signed-mean formulas all have the stated signs and factors. Every uncovered mixed triple incident to i contributes exactly twice to the sum of signed-pair deficits over j!=i. Hence the absolute row error is at most 7 delta_i/9. The argument requires the symmetry of E, which is present because C and C0 are symmetric.

5. **Covariance constants.** For n>=6, n(n-1)(n-2)>=5n^3/9. Together with total uncovered degree at most n^3/6, this gives f>=n^3/36>0. The mean correction is at most n^2/81 times squared norm. The remaining coefficient is exactly 2/9-7/54-1/81=13/162. Centering distinct retained real labels gives a nonzero vector. Common signed sum makes every block's centered dot product equal t, so its covariance quadratic form vanishes. The contradiction uses a real equality, not merely a congruence.

6. **Exceptional representations.** There are 3m^2-2m ordered triples with an internal repetition. B3 gives at most six ordered opposite triples for each fixed sum, whether or not that opposite triple has repetitions. The same bound on both sides is a safe union bound. A common coordinate can be chosen in nine position pairs and m values, leaving R4(t) ordered choices. For t!=0 and m>=6, the verified difference and off-difference estimates imply R4(t)<=4m-4. This produces the stated 72m^2-60m exception bound, including all degeneracies.

7. **Final polynomial and scope.** Expanding the good-block plus exceptional bound gives
   (2-1/5000)m^3 + (66+3/5000)m^2 - (56+1/2500)m,
   which is at most the displayed bound with 67m^2. The nonzero-shift hypothesis is essential for the exception bound. The abstract packing theorem itself does not require t!=0. Its covariance step cannot be transferred to a cyclic group by choosing arbitrary integer representatives, because congruent signed sums can differ by multiples of the modulus.

## Independent exact replay

The accompanying JavaScript replay enumerates candidate disjoint three-versus-three blocks on arithmetic real labels of sizes 6 through 12. For each shift, it selects three deterministic greedy signed packings. It checks 750 original families containing 4,274 blocks, and performs 2,250 pruning operations that retain only all-good blocks. Across original and pruned families it checks 188,154 ordered pair incidences. All integer calculations are within JavaScript's exact integer range.

The replay directly checks mixed-triple uniqueness, the 18-slots-per-block count, degree and pair deficit identities, the diagonal/off-diagonal Gram identities, the signed-mean identity, the absolute row-error bound, the covariance-zero identity after centering, and both the direct and pair-capacity pruning loss bounds. There were zero failures.

This is a finite identity and bookkeeping check. It does not establish the universal packing theorem, verify the near-complete-density contradiction numerically, optimize the constant 1/10000, or check B3 for the arithmetic-label examples. The examples test the abstract packing assumptions directly; arithmetic progressions need not be B3.
