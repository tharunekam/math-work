# Sparse integral rigidity from the full family of balanced moment sums

Fix h≥2 and fields K=F_q with characteristic p>h+1. Let ℓ=h+1, k=2h+1 and L=2k+1=4h+3. For a Bernoulli-θ parameter subset S of K, the natural map from the universal integral Freiman-ℓ group of Γ_h(S) to that of Γ_h(K) is an isomorphism with probability tending to one provided

    θ ≥ C_h (log q) q^(−(h+1)/((2h+1)(4h+3))).

In particular, the cubic chart has the same integral group ℤ⊕K³ on a random O(q^(101/105) log q)-size subchart. Here K³ denotes its additive group. This improves the power in the earlier [single-template thinning](RandomMomentFreimanRigidity.md) by using every balanced pair of disjoint ℓ-sets as a decoder. The bound suffices for integral group equality, and no optimal sensitivity threshold is claimed.

## Number and overlaps of the available formulas

Let ℱ consist of the k-element sets U of noncentral sites of a balanced pair of squarefree disjoint ℓ-sets, with 0 on the positive side. Choose one such signing per U, making its equation a decoder of the central label. The ordered pair count before rooting is ≫_h q^(h+2) by Cauchy applied to the q^h fibres of monic degree-ℓ polynomials' nonconstant coefficients. Diagonal pairs contribute O_h(q^(h+1)); every remaining pair in a fibre is disjoint. Each parameter occurs equally often as a positive role by translation symmetry. Each k-set admits only O_h(1) signings. Thus |ℱ|≳_h q^(h+1). This set family is invariant under nonzero parameter dilations, even if its chosen signings are not.

For any r specified distinct noncentral sites the number of U containing them is bounded, up to a factor depending only on h, by

| r | Upper bound |
| --- | --- |
| 1,…,h | q^(h+1−r) |
| h+1,…,2h−1 | q |
| 2h,2h+1 | 1 |

To verify the bounds, assign the specified sites to the two sides in all boundedly many ways, with 0 on the positive side. Two monic degree-ℓ root polynomials have h common coefficients below the leading term and above the constant, plus two independent constants. Prescribing r+1 distinct roots gives r+1 linear conditions in these h+2 unknowns. The subspace using the same varying constant on both sides contains the usual degree-≤h Vandermonde evaluation matrix, so the rank is at least min(r+1,h+1). For r≥2h, one side is complete and the other contains a prescribed site: the complete polynomial and the constant on the other side are determined. Each pair of split polynomials determines its two sets.

## Simultaneous availability in translated random samples

We prove that for every T⊂K with 1≤|T|≤L, some U∈ℱ has T+U⊂S, simultaneously with high probability. For a fixed T of size b discard the U for which distinct translates u+T and v+T overlap. Their proportion is O_h(1/q) by averaging dilations: any fixed nonzero u−v hits a prescribed element of T−T with probability at most b²/(q−1). Hence the remaining family has ≳_h q^(h+1) candidates whose b k tested sites are distinct.

In a Bernoulli-β sample let X count the surviving candidates. Then EX≳_h q^(h+1)β^(bk). For a fixed U, classify other V by the number r of sites v∈V with (v+T)∩(U+T) nonempty. For such v there are at most k b² possibilities. The table bounds the number of choices of V for each r≥1. Their expanded sets share at most br sites. These facts give Var X/(EX)² bounded, up to an h-dependent factor, by the sum of the following terms over their indicated ranges:

    [q^r β^(br)]^(−1)         for 1≤r≤h,
    [q^h β^(br)]^(−1)         for h<r≤2h−1,
    [q^(h+1) β^(br)]^(−1)     for 2h≤r≤2h+1.

The diagonal U=V is included by r=k. Disjoint expanded sets have zero covariance. At β=C'_h q^(−(h+1)/(Lk)), all terms tend to zero except possibly the last r=k at b=L, which is bounded by an arbitrarily small constant by taking C'_h large. In the middle range the critical exponent has positive slack because h−(h+1)(2h−1)/(2h+1)=1/(2h+1). Thus every T succeeds with probability at least 1/2 in one sample, uniformly for q large.

Take more than (L+2)log₂ q independent samples of that density. The failure probability for each T in their union is at most q^(−L−2), and there are O_h(q^L) possible T. Their union has Bernoulli density at most C_h(log q)q^(−(h+1)/(Lk)); by monotonicity the stated S works.

## Reconstructing every abelian assignment

For each x use a U with x+U⊂S to evaluate the central label f(x) by its signed sum of the k retained neighbours. For any two available U,V at x, take another W∈ℱ with

    [{x} ∪ (x+U) ∪ (x+V)] + W ⊂ S.

This uses at most 2k+1 centers. The evaluations for U and W commute by expanding the fully retained grids x+U+W using the balanced formulas, and likewise V and W. Consequently the filled value is independent of the chosen available formula. At retained x it equals the original value.

To verify any full balanced relation, with distinct support sites in T (including repeated summands via their coefficients), use one decoder W with T+W⊂S. Expand each filled value using W. Every shift of the original relation by w∈W now lies in S. Their integer linear combination proves the desired relation for the filled assignment. Every partial Freiman-ℓ assignment into any abelian group extends uniquely. Applied to the tautological generators, these formulas give inverse presentation maps. The full-field group is exactly ℤ⊕(K,+)^h for all sufficiently large q by [the large-field theorem](UniformMomentFreimanGroup.md).
