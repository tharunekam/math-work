# Near-triple incidence at every prescribed integer step

This refines CanonicalNearTripleRank.md by retaining the actual integer defect and allowing finite witnesses entirely within a finite feasible row.

## A short list of exact multiples

Let S consist of m bilateral slack sites in the sense of the companion paper, with allowance sH at each site for positive integers s,H. For U,V ordinary triples of original indices use only pairs whose actual discrepancy is a nonzero multiple of s of absolute value at most 6sH. The restriction of these signed multiplicity rows to S still has rational rank at least

    m log(H+1)/log(6H+1).

Indeed perturb by s(u−v) instead of u−v. Any collision now has d=sk with nonzero integer |k|≤6H, and the same two opposite displacements force separation of the trial grid. StepNearTripleDeformation.step_distinguishes proves this implication for actual ordered triples and arbitrary integer step, with an exact pinned Lean receipt in receipts/step-near-triple-kernel.json. The same nonzero minor as in the companion note supplies its characteristic bound.

One may prescribe many disjoint lists simultaneously. For example set T=floor(log n), H=floor(T^(1/3)), and choose all primes 6H<s≤T/H. An original cubic deadline supplies n−o(n) bilateral slack sites with allowance T on every large rank shell [n,2n), by the cited cube-contact bound. Each single prime produces rank (1−o(1))n. The lists of numerical defects attached to different primes are disjoint, since distinct primes exceeding 6H cannot divide the same integer ks with 1≤k≤6H. No common independence of basis choices across different lists is asserted.

## Three multiples through polynomial size at every canonical shell

Let an increasing lexicographically least B₃ row satisfy aᵢ≤C(i+1)³. Fix a large shell of n indices [n,2n). Uniformly for EVERY positive integer s≤c_C n^(3/2), some d in {s,2s,3s} has a signed triple-difference matrix of rank at least n/36 on this shell. The field may be the rationals or any specified field of characteristic greater than three. The winning d can depend on the field. As s varies, at least floor(c_C n^(3/2))/3 distinct physical defects have this rank lower bound, since each positive d can serve at most three different steps.

For the short-gap estimate, let F=A∩[0,s], M=|F|. The deadline implies M≥floor((s/C)^(1/3)) whenever these initial ranks exist. Every positive realized gap b−a≤s and each x∈F other than b produce a proper signed value a+x−b in [−s,s−1]. There are at most two ordered proper representations per integer, by B₃. Distinct gaps come from distinct ordered pairs by B₂. Thus their number G(s) satisfies (M−1)G(s)≤4s. For sufficiently large s this gives G(s)≤8C^(1/3)s^(2/3). For the bounded remainder use G(s)≤s. Taking c_C small enough ensures that no more than n/2 incoming gaps of the shell have length ≤s. The same argument is valid for finite rows whose length reaches the end of the shell; the required anchor ranks are at most O_C(s^(1/3)).

For any of the other indices i, lower aᵢ by s and leave all other sites at their exact old values. This preserves the order and deadlines. It must break B₃ by lexicographic minimality, hence there are two old triples U,V with d=ks where k is their multiplicity difference at site i and 1≤k≤3, after choosing the orientation. Thus every one of the at least n/2 retained columns is nonzero in some row of the union of the three matrices. This remains true in characteristic larger than three. Each basis row has support on at most six columns. A basis of the union of the row spaces therefore has at least n/12 members. Subadditivity of rank gives at least n/36 in one of the three matrices.

## A broader list on arbitrary finite B₃ rows

There is a complementary statement that uses no lexicographic condition and allows a prescribed step up to the cubic scale. If n≥6 vertices of an ordinary B₃ row have diameter at most Dn³, put M=ceil(256(D+1)). For every 1≤s≤n³/64, some 1≤k<M has at least n³/(48M) pairs of three-site representations at exact defect ks with all six sites distinct, provided n≥288M. A matching of at least n/(576M) such six-site records has pairwise disjoint supports. Their incidence rows are linearly independent in every characteristic, for this same defect. The constants may be used on an arbitrary chosen cubic-span subrow, so all vertices can be required to lie in a prescribed rank shell.

For the proof, the set B of three-distinct-site sums has cardinality binom(n,3)≥n³/12. The M translated label sets B+j s, 0≤j<M, fit into at most 3Dn³+(M−1)s+1≤(7M/256)n³ integer positions. Their total occupancy M|B| is at least twice that number. Cauchy–Schwarz gives at least 2M|B| collisions of translated labels counted with order, including M|B| trivial coincidences. Hence

    2 Σ_{k=1}^{M−1} (M−k)|B∩(B+ks)| ≥ M|B|.

At least one k has |B∩(B+ks)|≥n³/(24M). For each such fixed nonzero displacement the number with a common site in the two old triples is at most 6n²: choose the shared site and use the at-most-6n bound for the remaining ordered two-positive, two-negative discrepancy from HereditaryResidueSieve.md. The stated threshold on n leaves n³/(48M). In the remaining family a fixed vertex lies in at most 2n² records, since its two partners specify one label and the other label then has a unique triple. Greedy disjoint selection loses at most 12n² records per chosen record. This proves the matching. The bounded-pattern argument in MicroscopicFixedDefectWitnesses.md also underlies this proof; keeping s as a moving prescribed parameter makes the quantifier and its permitted range explicit.

## Finite equivalent test for the unrestricted problem

If a length-N feasible B₃ row exists for an integer cubic cap, its lexicographically least feasible length-N row satisfies all the canonical claims above, with every test restricted to this one finite row. The argument uses only lexicographic minimality among rows of the same length; no witness from a later extension is required. The cube-contact estimate is uniform in the ambient finite row. Conversely, arbitrarily long finite feasible rows obeying the strengthened internal tests give an infinite B₃ path by finite branching of the deadline tree. Thus for each fixed C, the existence question is unchanged by imposing these additional finite rank and exact-defect conditions. A rank obstruction ruling out every C remains open.
