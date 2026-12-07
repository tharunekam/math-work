# Repeated four-site discrepancies with exactly equal rank sums

Let the ordinary integer B₃ row have increasing one-based enumeration aᵢ and let D(A) contain every positive site difference, with witnesses allowed anywhere in the row. Suppose aᵢ ≤ C i³ for all sufficiently large i. Fix 0 < η ≤ 1 and 0 < σ < 1/2, and put ε = (1/2−σ)/5. For all sufficiently large integer H the conclusions below are uniform in the following choices.

* Take positive integers s,J with sJ ≤ H^σ. For every dyadic m in [H^(1/2),H^(1/2+ε)] and every integer 1 ≤ k ≤ H^ε, retain an arbitrary subset of at least ηm starts i in [m,2m). Mark each retained arc (i,i+k) with one of J colors. The sets and colors may depend separately on m,k and on the entire sequence.
* A counted record is a quartet with ranks i < i+k < j < j+k, where the two starts are retained in the same (m,k) family, their colors agree, and j−i > floor(H^(2ε)). Its two physical pair sums have positive absolute difference d < H divisible by s. The two rank sums are **exactly equal**, i+(j+k)=(i+k)+j. Every such d lies outside D(A).

There are at least c H(log H)²/(sJ) **distinct** such quartets. More strongly, at least

    c H^(1/2−ε) (log H)²/(sJ)

different d each have at least c (log H)²/J pairwise site-disjoint quartets. Here and below positive constants may depend on C,η,σ; they do not depend on H, s,J, or the marked sets. In particular for every δ>0 the unmarked row has, below every sufficiently large H, at least H^(1/2−δ) different nonnative discrepancies, each admitting at least c(C,δ)(log H)² disjoint records with equal rank sums. The rich labels occur arbitrarily far out. This excludes a cubic cap if the maximal size of a disjoint equal-rank-sum family at label d is o((log d)²) as d tends to infinity. Contraposition with the increasing-enumeration characterization gives the zero lower cubic density under that extra condition.

## Finite count

Write gᵢ=aᵢ₊ₖ−aᵢ. Summing over m consecutive starts cancels two overlapping rank windows or exchanges the two widths if k>m. The exact bound, valid for an arbitrary increasing row at any start t and any width w, is

    Σ_(i=t)^(t+w−1) (aᵢ₊ₖ−aᵢ) ≤ k (a_(t+w+k)−a_t).

For our m this is at most 27Ckm³ when H is large. At least ηm/2 retained starts have gᵢ ≤ 54Ckm²/η. Partition those R starts by (floor(gᵢ/H), gᵢ mod s, color). There are at most B ≤ c₁ Jskm²/H possible cells, since m² ≥ H. Within cells the number of unordered pairs is at least R(R−B)/(2B) by Cauchy–Schwarz. Discarding pairs with j−i ≤ Y=floor(H^(2ε)) costs at most mY. Thus at least c₂H/(Jsk)−m/2−mY pairs survive. The ratio of the error to H/(Jsk) is O(H^(1/2+4ε+σ−1))=O(H^(−ε)). The remaining pairs have j−i>k.

No two of their distinct gaps coincide, by B₂. Equal colors, a common length-H cell and the common residue give 0<d<H, s|d. If d=y−x for sites x<y, comparison of the two gaps gives an equality of three-sums. Under B₃ two nonzero directed gaps differing by an old gap have a common positive endpoint or a common negative endpoint. The two rank intervals here are strictly separated. This also works when x or y is among the quartet. The ordered four ranks recover i,j,k, and i identifies the unique dyadic m. Consequently summing over k contributes Σ1/k of order log H and summing over m supplies another factor of order log H.

## From a count to disjoint rich labels

Orient the two physical pairs of each quartet so that their difference is d>0. Different records at fixed d have disjoint positive supports and disjoint negative supports. For if one positive is shared, cancel it and use B₃ on the resulting three-sum equality. The other positive of the first record cannot be one of its own negative sites, so it must match the other positive of the second record. Cancellation recovers both negative sites. Negation treats shared negatives. An oriented record determines the ordered quartet by sorting its four sites. Thus one site's total degree is at most two and a chosen quartet meets at most four others. Greedy selection keeps at least one fifth in every finite fiber.

All physical sites considered have rank at most 3H^(1/2+ε), so each label occurs at most 3H^(1/2+ε) times over **all** widths and octaves combined. There are at most H/s possible labels. Those with fewer than c₃(log H)²/J records account for at most half the total when c₃ is small. Dividing the remainder by the single-label upper bound gives the asserted number of rich labels. For the H^(1/2−δ) corollary choose σ close enough to 1/2 that ε<δ, and put J=s=1. For the little-o corollary take an unbounded sequence of rich d≤H; comparison of log d with log H has the needed direction.

## Checks and scope

[RankBalancedQuartets.lean](RankBalancedQuartets.lean) proves the moving-window variation and the equal-rank, nonzero, outside-global-gap assertions with ordinary list triple uniqueness. The [native importer receipt](receipts/RankBalancedQuartets.verified.json) covers these assertions. The Cauchy count, octave sum and disjoint-fiber extraction above are paper proofs. The previously established same-sign matching property without rank constraints is in [FullDifferenceReadout.md](FullDifferenceReadout.md).

The [independent finite check](checks/check_rank_balanced_quartets.py) enumerates every rank-balanced quartet on two carry-free moment-curve rows and on a digit fixture, verifies exact three-sum uniqueness with repetitions, and tests the finite cell inequality under erasures, strides, and colors. It also plants twelve disjoint balanced quartets at the single discrepancy 3. The [counts](receipts/rank-balanced-discrepancy-checks.json) distinguish global quartets from accepted marked comparisons. A rich discrepancy is compatible with B₃; the theorem supplies a necessary condition for positive lower cubic density. It does not settle the unrestricted Erdős 41 statement.
