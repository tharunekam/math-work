# Odd continuant cost near a trace extremum and the second sphere

Write C_a = [[a,1],[1,0]], A=C_3, u=(3+√13)/2, α=u^(1/4), B=A²=[[10,3],[3,1]], and L_j=tr(B^j)=u^(2j)+u^(−2j). Give a digit a≥1 cost a+1 and a positive digit word W its total cost m. There is an absolute γ>0 such that for every fixed integer c, every word with tr(W)=L_j+c and **odd m** satisfies

    m ≥ 8j + γ log(j+1) − O_c(1).

Consequently for every sufficiently large j, including the even moduli L_j, at radius 8j+1 the original projective sphere loses exactly 20 elements under reduction modulo L_j, and the original signed SL₂ sphere loses exactly 40. Among all integral projective vertices of distance at most 8j+1 there are exactly 24 double fibers and all other fibers are single. At odd L_j the result already holds for every j≥2. There are genuine small exceptions to the eventual conclusion: at j=6, L_j=1,684,802, the projective/signed sphere losses are 118/236.

## Restrict the exceptional digits using the real norm

The Euclidean operator norm of C_a is (a+√(a²+4))/2. Its logarithm divided by a+1 is maximized uniquely at a=3 (the original sharp norm estimate), and tends to zero. There is therefore an absolute η>0 such that

    log||C_a|| ≤ (a+1)(log α − η)   for every positive a≠3.

Let D be the sum of the costs of all non-three digits. For all sufficiently large j in terms of c, tr(W)≥u^(2j)/2, so ||W||≥u^(2j)/4. Since the trace of a product is cyclically invariant, choose a cyclic starting digit and write W as the alternating product of single bad digits C_{a_i} and blocks A^{r_i}, permitting r_i=0. Put t=#bad digits and s=m−8j. Submultiplicativity gives ηD ≤ s log α + log 4, and hence D,t=O(s+C) with absolute constants. Odd m forces at least one even digit and thus t≥1.

## All the paths are even, term by term

The conjugate of u is u'=−1/u, the ring O=ℤ[u] consists of algebraic integers, and δ=u−u'=√13=2u−3. The two eigenprojectors of A are (A−u'I)/δ and (uI−A)/δ. Expand the trace independently at each A^{r_i}, choosing one of the two eigenvalues. With N=Σr_i this gives

    δ^t tr(W) = Σ_{I⊆{1,…,t}} d_I u^{N−2Σ_{i∈I}r_i}.

Here each d_I is in O. It is a trace of a product of single bad digits and projector numerators, with a sign from (−1)^{Σ_{i∈I}r_i}. In either real embedding the sum of the absolute coefficient values is at most exp(O(D+t+1)). Indeed, the two projector numerators have fixed bounded norms in both embeddings. The product of the bad digit norms is at most α^D. A matrix trace contributes at most a further factor of two, and there are 2^t choices. In particular the bound is independent of the lengths r_i.

Modulo 2, O/(2)=𝔽₄ because u²+u+1 is irreducible, and δ reduces to 1. The two projectors are the diagonal rank-one projections onto the distinct eigenlines of A in 𝔽₄². Every odd digit reduces to A and preserves both lines. Every even digit reduces to J=[[0,1],[1,0]], which interchanges them: the two lines are spanned by (u,1) and (u²,1) and u³=1. A product of the chosen projections and digit maps thus has trace zero unless a path through the selected eigenlines closes. Odd m means there are an odd number of even digits, so no such path closes. This proves that every d_I is in 2O separately, including terms with coincident exponents and zero-length blocks.

## An upper cluster must extend linearly far in the exponent

Move δ^t(u^{2j}+u^{−2j}+c) to the left. There are at most 2^t+3 terms and bounds M,M' on the sums of absolute coefficient values in the two real embeddings, with log(MM')=O(s+C)+O(log(2+|c|)). Coefficients of the terms at ±2j coming from the prescribed trace are units modulo 2.

Choose an integer K≥1 with u^K>MM'. Partition the multiset of exponents at successive gaps ≥K. Every cluster must sum to zero independently. In fact, subtracting the least upper exponent v makes the upper partial sum an algebraic integer Y whose conjugate is at most M' in absolute value, because |u'|<1. Thus Y≠0 implies |Y|≥1/M' by its integer norm. The original lower partial sum is at most M u^{v−K}<u^v/M'. Consequently both sides of the gap vanish. Repetition proves the cluster statement. The argument applies to arbitrary negative exponents since u is a unit.

Consider the cluster of the prescribed high term at exponent 2j. If it contained neither of the other prescribed exponents 0 and −2j, normalizing its minimum exponent to zero and reducing modulo 2 would leave a single nonzero unit, by individual divisibility of all d_I. The cluster therefore has span at least 2j. It contains at most 2^t+3 terms with consecutive exponent gaps less than K. We obtain

    2j ≤ (2^t+2) K,
    t ≤ C₁(s+C₂),       K ≤ C₃(s+C₂+log(2+|c|)).

Taking logarithms proves the stated bound, with absolute coefficient γ and an additive constant depending on c. This proof supplies effective constants via the single-digit gap, the two fixed projector numerator norms, and the displayed inequalities.

## Returning to actual registered spheres

For n=L_j and R=8j, the trace-square window (b9b98d6e4b9074fbb7701bb6cef156dc4fcc4c1d) says every nontrivial projective congruence class represented in based length ≤2R+2 must arise from a trace-n digit root of cost at most R+1, up to sign and conjugation; non-hyperbolics have already been excluded here. The logarithmic theorem with c=0 rules out odd cost in this window for all sufficiently large j. At even cost the sharp trace envelope forces exactly the all-three word A^{2j}. The based-word and midpoint enumeration in d656a3308d26f5d01b17ee635c967a56f3f66a8d applies as soon as the all-three root is the only root. Its use of odd n was solely to establish that uniqueness. The centered templates for the all-three class, their enumeration of distinct integral endpoints, and their exact double-fiber count apply to either parity of the modulus. In particular projective ± is still a free two-sheeted quotient of the signed group at even n>2, and no pure translation endpoint participates. This gives ball loss 24, preceding ball loss 4, and sphere loss 20 in the projective group and twice this in the original signed group.

The trace-divisor enumerator 9394c86f24b90263f006ce04fa4e7489252ffbe6 and physical output 26777b74ac976b85b5940b6f6c7d899652bfa12a show the j=6 exception. Its two distinct odd-cost 49 roots have 9 bad digits each. Independent exact quadratic arithmetic at e65ec819631396d9dd4a78d274b64c6c50a7b5ae checks all 1,024 individual projector coefficients across the two roots and reconstructs their integer traces; original output c2164fe21c95ca4410c7f068e89fb006c1cd4dd7. The eventual theorem is proved by divisibility and separation for all words. Neither this radius window nor its finite exceptional pattern decides global sphere unimodality.
