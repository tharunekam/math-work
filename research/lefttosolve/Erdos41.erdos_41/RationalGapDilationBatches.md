# Sharpness of the rational gap-dilation floor using finite integer chains

For each coprime s>r≥2 there is an infinite ordinary B₃ set A⊂ℕ for which, with P,D and M from *RationalGapDilation.md*,

    M(R)=o(P(R)²),        liminf M(R) log R / P(R)² = log s.

Every affine map of slope s/r has only finite integer orbit segments apart from its one possible fixed point. Thus the sharp constant is attained even when no infinite rational geometric ray is available. The integer case s≥3 already has the single-ray example.

## Constructing finite stages

A chain of length L+1 has core sites g_i=r^(L−i)s^i for 0≤i≤L. In a nonzero integer-coefficient relation among the g_i the first nonzero coefficient is divisible by s: divide off the lowest power of s and reduce modulo s using coprimality. In particular unequal multisets with at most two terms on either side cannot have equal sums. Nor can two distinct multisets of three terms each do so. When s=3 a coefficient of magnitude three fills one whole side at the smallest remaining site, while all three sites opposite would be larger. The same argument works for s>3.

Start with a finite positive B₃ stage, for instance a singleton. Let n be its size, R₀ its maximum, and Z the number of starting sites of all chains used, counting that singleton as a one-site chain. Add J chains of length L+1 at sites

    T c_j g_i,       1≤j≤J,  0≤i≤L,

where T>10(1+R₀). Use positive integer multipliers c_j∈[C,2C) with C=2(n+J(L+1)+1)^6. One can choose them so all sites are distinct and their union with the old stage is B₃. To check this, compare all pairs of ordered triples of formal site labels, including repetitions. The difference is an affine linear form in the c_j. A nonconstant form vanishes with probability at most 1/C under independent uniform choices, by exposing one coefficient last. There are strictly fewer than C candidate comparisons. A constant nonzero form is harmless. A form identically zero has the same multiset of labels on both sides. Indeed consider a group of new labels whose multisets differ but whose standalone contribution balances. The divisibility argument forces three copies of the smallest unmatched site on one side, using up all three slots. Other new groups and positive old sites on the opposite side cannot then occur, because their own coefficient or positive constant could not cancel. The other three slots must all be from the same group, contradicting the chain B₃ proof. If no new group differs, the remaining equal-cardinality comparison is old and hence diagonal by B₃ and padding. Site coincidences between distinct labels also would give a forbidden pair of triple multisets by repeating either site. The probabilistic existence proof is finite, and one may equivalently select the lexicographically first passing tuple by exhaustive test.

Every new within-stage gap is at least T since distinct new sites are multiples of T. Every gap to an earlier site exceeds R₀. These separation conditions persist, so through any completed-stage maximum the full set of small gaps is already known. Write R_k for the maximum at stage k and u_k for its least new start. The starts are in [u_k,2u_k], each chain grows by q=s/r, and u_k>2R_(k−1).

Choose J_k=ceil(sqrt(n(Z+1))) using the previous stage totals. Choose L_k increasingly large after T,J_k have been fixed. We can require L_k→∞, n/Z→∞ for the new totals, and

    log(T·2C) = o(L_k),

for instance by taking the log-to-length ratio less than 1/k and the new n/Z greater than k². This is possible since C is polynomial in L_k at fixed past data. The choices give J_k/Z→∞ and J_k/n→0 along the old totals. At the new endpoints Z_new/J_k→1 and log R_k=L_k log s+o(L_k).

## The full gap spectrum between endpoints

Whenever both endpoints of an A-gap are non-starts, each has its (r/s)-multiple in A. Their scaled gap therefore lies in D and contributes no error. For R_(k−1)≤R≤R_k, every missing gap thus has an incident start in stages ≤k. Every old start is at most R. Its partners within gap R are at most P(R)+O_q(J_k), since sites in (R,2R] can only be in the current stage and each of its J_k geometric chains has O_q(1) sites there. For a current start a there are two cases. When R≥u_k/2, a+R≤5R, giving the same estimate by counting each chain in (R,5R]. When R<u_k/2, its possible partners lie in [u_k/2,5u_k/2], which contains no old sites and O_q(J_k) current sites. Future sites contribute no gap ≤R by stage separation. Consequently

    M(R) ≤ (Z+J_k)(P(R)+O_q(J_k)) = o(P(R)²)

uniformly throughout these possibly long intervals, since P(R)≥n and (Z+J_k)/n→0.

At the actual completed endpoint R_k an even simpler upper bound is M(R_k)≤(Z+J_k)P(R_k), while P(R_k)≥J_k(L_k+1). Combining with the endpoint estimates gives liminf M(R) log R/P(R)²≤log s. The reverse inequality for all subquadratic-error B₃ rows is precisely the path-divisibility lower bound of *RationalGapDilation.md*. This finishes the sharpness proof.
