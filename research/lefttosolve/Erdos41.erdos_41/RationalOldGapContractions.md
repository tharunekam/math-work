# Terminal old gaps for rational contractions

Let A be an ordinary B₃ set of nonnegative integers, finite or infinite, and let D be its set of positive differences. At a scale H write n=|A∩[0,H]|. The conclusions below require n≥λ H^(1/3) only at the particular starting scale, with fixed λ>0 and H sufficiently large. A global positive cubic lower bound gives the conclusions at every sufficiently large scale.

Fix a finite list of affine maps f_i(x)=r_i x+t_i of rational slope 0<r_i<1. An old positive integer d is terminal if no f_i(d) is an old positive integer. Each of the following conditions implies that D∩[1,H] contains at least c·n² terminal gaps for a positive c depending only on λ and the finite map list.

* All maps have a common fixed point (in particular all t_i may vanish).
* The maps need not share a fixed point, but Σ_i r_i^(1/3)<1.

Thus simultaneous absence of predecessors is forced for a positive fraction of the full critical gap set. It is possible for A to lie in a nontrivial initial arithmetic progression throughout; the assertion still distinguishes an old divided gap from mere divisibility. If the number of terminal gaps is o(H^(2/3)), then |A∩[0,H]|/H^(1/3) tends to zero. A subsequential version holds at every sequence where the terminal count is o(H^(2/3)).

## Elementary finite estimate

A single residue class modulo q contains at most (18H/q+6)^(1/3) sites of A∩[0,H], by dividing that fiber by q and counting distinct three-sums. For a fixed residue b modulo q, at most n(18H/q+6)^(1/3) positive internal differences of the row can equal b modulo q: for each lower endpoint there are at most that many choices for the upper one. Every internal positive gap is distinct.

For K successive maps, let f denote their composite, of reduced rational slope u/v. If f(d) and f(d′) are both integers at two integer inputs, then v divides d−d′. Thus the admissible beginning values lie in at most one residue class modulo v, regardless of the translation term. Choose H at least the largest of the finitely many denominators at this K. For any set of distinct composites covering all length-K words, the number of internal positive differences capable of any length-K path through positive old gaps is bounded by
$$
 3n H^{1/3}\sum_f v_f^{-1/3}.
$$
Only the final integrality condition is used for this upper bound; all intermediate old-gap requirements can only reduce the count.

In the common-fixed-point case distinct composites are determined by products of the slopes. If there are s maps and ρ=max r_i<1, there are at most binom(K+s−1,s−1) such products. Their reduced denominators are at least ρ^(−K), since their numerators are positive integers. Hence the sum above is ≤binom(K+s−1,s−1)ρ^(K/3), tending to zero. Without commutation, count all ordered words; their denominator sum is ≤(Σ r_i^(1/3))^K. In either case fix K so that the relevant bound is ≤λ/24. Then at most n²/8 internal gaps can start a length-K successful path. There are binom(n,2)≥3n²/8 internal gaps once n≥4, leaving at least n²/4 starting gaps that cannot support a path of length K.

From any such beginning, take any available successful map repeatedly until reaching a terminal. This must happen in fewer than K steps. For H beyond all t_i/(1−r_i), every successful positive image of a gap ≤H is still ≤H. For a fixed terminal d and a fixed composite there is at most one preimage because the slopes are positive. The number M of distinct composites of length <K is at most binom(K+s−1,s) in the common-center case, and at most Σ_{j=0}^{K−1}s^j generally. Thus there are at least n²/(4M) different terminal gaps in [1,H]. Under a global lower count |A∩[0,H]|≥λH^(1/3), positive-gap padding also gives |D∩[1,H]|≤8H^(2/3)/λ for all sufficiently large H, so the terminal fraction is bounded below by λ³/(32M).

## A single rational expansion or contraction

Let u,v be coprime positive integers with v≥2, r=u/v, and fix K with v^K≥(12/λ)^3. Here a starting gap supporting K successful multiplications by r must be divisible by v^K. At most n·3(H/v^K)^(1/3)/2≤n²/8 internal positive gaps are divisible, using the sharper same-residue unordered-pair count. The same first-failure argument gives
$$
 |\{d\in D: d\le H\max(1,r^{K-1}),\ r d\notin D\}|\ge n^2/(4K)
$$
where membership of r d in D includes integrality. For expansion the endpoint cutoff is enlarged by the displayed constant. Applying this to H=floor(X/max(1,r^(K−1))) gives the corresponding uniform lower asymptotic bound at X, with floor errors absorbed in the liminf. Consequently a putative positive-cubic row has a positive-scale discrepancy even for exactly commensurable dilations; its weak continuum limits alone do not impose this integral test.

## Infinite rows without a growth hypothesis

There is also a qualitative algebraic dichotomy obtained from InfiniteGapReconstruction.md. For coprime u,v>1 and any infinite one-sided B₃ row, the number of old d≤H of A for which u d is absent from vD, divided by |A∩[0,H]|, tends to infinity. If it were bounded along some sequence, apply integer discrepancy quantization to uA and vA to obtain an integer t such that every sufficiently large a∈A satisfies ua=vb+t with b∈A.

When u<v, b=(ua−t)/v contracts every sufficiently large a. There are only finitely many missing predecessors and finitely many bounded exceptional sites. Repeated contraction partitions the row into finitely many paths, with at most one expanding child per vertex. An infinite row must have an infinite increasing path of children. For y(a)=(u−v)a−t one has y(b)=(u/v)y(a). Along the children the multiplier is v/u, whose reduced denominator u>1 forces a nonzero initial integer y to be divisible by u^j for all j. The case y=0 gives only the affine fixed point. When u>v, start at one sufficiently large nonexceptional a and iterate b; this gives an increasing integer path with multiplier u/v on y, again impossible since v>1. This proves divergence in both orientations.

For the contraction 1/m with integer m≥2, finite normalized loss occurs exactly for rows that, for one common integer shift t, form a finite union of finite or complete forward orbits for x↦mx+t, possibly including its fixed point. Indeed all sufficiently large sites must have an old predecessor for this map, by discrepancy quantization. Following predecessors ends at one of finitely many seeds or the fixed point, and each seed gives a path with at most one child per vertex. Conversely finitely many such paths have only finitely many missing predecessors, so the reconstruction theorem applies. In this case the normalized loss is the integer number of sites without a predecessor in the aligned copy. Such rows have counting growth O(log H). The same proof for an eventually increasing integer polynomial P of degree ≥2 shows that finite normalized loss against the positive differences of a B₃ image row P(A) forces finitely many forward orbits for one P+t and hence O(log log H) growth, provided P(A) is itself ordinary B₃.

Finite trajectory audit: `node verify_old_gap_contractions.js` returns `{"rows":458,"tests":3669,"internalStarts":12938,"shortPaths":12918,"witnessedLongPaths":20}`.
