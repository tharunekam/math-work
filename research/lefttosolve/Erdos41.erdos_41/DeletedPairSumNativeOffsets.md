# Recovery of physical native offsets after deleting a positive fraction of unmarked pair sums

Let F be m distinct old sites from an ordinary integer B₃ set A and W any finite subset of A. For every positive difference d=v−u with u,v∈F, use the |W| observed pair-sum adjacencies

    u+x, v+x  (x∈W).

The starting positions are distinct. Different unordered pairs of F give different d. Suppose all sums F+W lie in the observed region before corruption. Delete any e observed pair-sum values; arbitrary extra insertions are allowed. Write R′(d) for the final number of surviving observed pairs at shift d. The simultaneous deficit satisfies

    Σ_{d∈D(F)} (|W|−R′(d))₊ ≤ 2(m−1)e.                 (1)

In particular, for any h>0, all but at most 2(m−1)e/h positive gaps in F retain at least |W|−h observations. The coefficient 2(m−1) is exact for one deleted value using two distinct early sites when W=F.

To prove this, call (u,v,x) lost when at least one of its two actual observations was deleted. For fixed x define k_x to be the number of u∈F with u+x deleted. The exact number of lost triples, summed over all early gaps, is

    Σ_{x∈W} [binom(m,2)−binom(m−k_x,2)]
       = (m−1) Σ k_x − Σ binom(k_x,2).

A single deleted value has a unique unordered pair representation in the entire A by Sidonicity, hence contributes at most two to Σk_x. The expression with the square correction gives (1). When W=F, write e_F for the number of deleted members of F+F, and e_diag for those of the form 2a, a∈F. Then Σk_x=2e_F−e_diag exactly. For a single deleted strict sum p+q, the only nonzero k_x are k_p=k_q=1, giving exactly 2(m−1) lost triples. Distinct surviving triples for any fixed shift give distinct starting positions, and extra insertions cannot hurt the lower bounds.

## One physical cutoff with two-sided corruption

Take U=q³, F=W=A∩[0,U]. Observe only (A+A)∩[0,2U]; no moving scale or first-site information is needed. Suppose a bounded-price candidate has m≥c q, where c>0 does not depend on q. Under the Sidon-projection or bounded chart-moment hypotheses in PhysicalSidonProjectionSlices.md and PhysicalChartEndpointMoment.md, at least γq² distinct gaps in D(F) are among the tested chart-offset values, for a fixed γ>0 depending on the candidate and chart constants.

By (1) all but at most 4e of these genuine offsets have R′(d)≥m/2≥c q/2. Thus **even if e=o(q²) true observed sums are deleted, and arbitrarily many entries are inserted**, at least (γ−o(1))q² distinct tested offsets have ≥c q/2 observed adjacencies. One can allow e≤γ q²/8 and retain γ q²/2 offsets. Consequently a sequence of charts and observations for which e=o(q²) and for every fixed ε>0 only o(q²) tested offsets have R′(d)≥εq forces the original normalized lower counting density to be zero. It suffices to impose this along one sequence of q→∞. An arbitrary exceptional sumset value need not be classified. The implication uses the scarcity of *all* high-scoring tested shifts. With insertions, one high score by itself need not identify a native shift.

## Certifying individual directions with deletion-only observations

There is a stronger inverse classification if S′ is a subset of the actual observed support. Assume N(U)=m≥cU^(1/3), and write H=jU. As in OriginPairPeakChartWindows.md choose K depending only on c so that some 2≤j≤K has N(H−U)≥9N(H)/10. One may choose (10/9)^(K−1)c>3K^(1/3). Let M be the clean maximum, M′ the observed maximum and W=A∩[0,H−U]. We have m≤M≤N(H), so |W|≥9M/10. Apply (1) at h=M/20. At most 40e early directions can fall below 17M/20. Provided 40e<binom(m,2), at least one early direction attains ≥17M/20, whence M′≥17M/20. Also M′≤M under deletions.

Now take the observed threshold R′(d)>4M′/5. Every early direction with score ≥17M/20 passes. For every nonnative shift the censored cap yields R′(d)≤2M/3+1< (4/5)(17/20)M≤4M′/5 as soon as M>75. Thus every passing shift is genuinely native and all but 40e of the early native shifts pass, simultaneously. In particular e=o(q²) retains Ω(q²) individually certified tested native shifts under the same physical chart hypotheses. The guarantee applies at a favourable comparable cutoff; testing the union indiscriminately at heavily corrupted *other* cutoffs does not inherit its no-false-positive conclusion.

## Replays

checks/verify_pair_observation_loss.js exhausts all 33,864 deletion subsets on consecutive prefixes of sizes 2–5 of an ordinary B₃ row, then checks 256 varying observation windows on the twenty-site parent. Each run recomputes actual unordered sums, the loss count, the degree-square correction, and the sharp single-deletion coefficient where applicable. Randomized runs also introduce adversarial extra entries and directly recompute each observed shift. The exact integer receipt audits 1,984,817 records. PairObservationLoss.lean implements the underlying list-record cover and its 2(m−1)e bound in stock Lean; its replay status is tracked independently of this arithmetic check.
