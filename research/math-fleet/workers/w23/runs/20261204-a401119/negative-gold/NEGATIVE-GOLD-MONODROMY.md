# A401119: a growing exclusion range for negative Gold powers

Ordinary proof, not a Lean receipt or a solution of A401119. Work over characteristic two. Write n=2m, Q=2^m, k≥2, D=2^k+1. Consider d>0 congruent to −D mod 2^n−1. The theorem below excludes even non-unit d; the exact upper bound applies for even k. Equivalent representatives obtained by rotating the two omitted binary positions are covered.

**Consequences.** If m≥6k+6 then the derivative of the power map has at least six inputs at one output. For every fixed even k it eventually has differential uniformity exactly 2D, over every even extension of sufficiently large degree. In particular for k=2 its differential uniformity is exactly 10 in *all* even degrees n≥6 where d is a unit. None of this settles the unrestricted canonical upper bound. The genus argument below uses standard theorems; its Lean dependencies have not been discharged.

## Quotient by the paired inputs

Write t=x²+x and u=1/t for x outside {0,1}. Let L_k(t)=sum_{i=0}^{k-1} t^{2^i}. It telescopes to x^{2^k}+x. The derivative is
  (1+L_k(t))/t^D = P_k(u),  P_k(U)=U^D + sum_{i=0}^{k-1} U^{D-2^i}.
Indeed the common denominator of the two inverse powers is t^{2^k+1} and their numerator is x+x^{2^k}+1. Two different u give disjoint input pairs. For every u∈GF(Q)*, X²+X=u^{-1} has two roots in GF(Q²), since this is a quadratic over GF(Q). Away from b=1 every derivative fiber in the full field consequently has at most 2D inputs, by the degree of P_k; at b=1 and even k, P_k(1)=1 and P'_k(1)=0, so there are at most D−1 distinct polynomial roots plus the extra pair {0,1}. Arbitrary nonzero input differences reduce to 1 by homogeneity.

## Ramification and symmetric monodromy

The map P_k:P¹→P¹ has odd tame ramification D at infinity. At 0 it has tame index h=2^{k-1}+1 because h is its lowest exponent. Away from zero, its derivative vanishes precisely when L_{k-1}(1/u)=1: P'_k(u)=u^{2^k}(1+L_{k-1}(1/u))². Those reciprocals y=1/u are exactly the trace-one elements of GF(2^{k-1}), since L_{k-1}(y)^2+L_{k-1}(y)=y^{2^{k-1}}+y. There are w=2^{k-2} of them, all simple before squaring. At such a point, P_k(u)=u^{2^k}=u², hence all nonzero critical values differ. The coefficient of Z² in P_k(u+Z) is u^{2^k−3}: among the exponents only D−2 is 2 or 3 modulo 4 (it is 3). Thus each corresponding branch has one point of index two with different exponent two (the derivative has a double zero), all other points unramified. This gives one transposition, ramification groups I₀=I₁=C₂ and I₂=1 at each such branch. Over 0 the only ramification is the single h-cycle; other critical values are nonzero. The polynomial map is separable and connected.

Its geometric monodromy group is primitive. A proper nontrivial block size s divides the odd D, so s≤D/3<h. The h-cycle cannot act trivially on the blocks because its support cannot fit into one block. If it moves a block, every moved block lies entirely in its support; that support is a *single* cycle, hence a union of entire blocks. This forces s|h, contradicting gcd(h,D)=1. A primitive permutation group containing a transposition is the full symmetric group: the graph of all conjugates of the transposition has connected components forming blocks, and on a connected graph the edge transpositions generate all permutations. The geometric and arithmetic groups therefore both equal S_D. In particular the Galois closure is geometrically connected over GF(2), and the same holds for the cover of ordered triples of distinct roots.

## Explicit triple bound

Put C=D(D−1)(D−2), f=D−h, F=f(f−1)(f−2) (zero for f=2), and T=(D−2)(D−3)(D−4). The ordered-triple cover has degree C. On triples the full D-cycle has no short cycles. The h-cycle fixes F triples, with all other orbits of length h. Each transposition fixes T triples, and the other orbits have size two with different two. Riemann–Hurwitz gives its geometric genus g by
  2g−2=−2C+C(1−1/D)+(C−F)(1−1/h)+w(C−T).
In particular C−T=6(D−2)², so g≤D³. At most (w+2)C≤D⁴ geometric points lie over the branch values, infinity included. Hasse–Weil now produces a rational point off the branch locus whenever Q+1−2g√Q>D⁴. That point is an ordered triple of distinct nonzero roots in GF(Q) and supplies six distinct derivative inputs in GF(Q²). It suffices that Q≥16D⁶: the error is at most Q/2 and D⁴<Q/2. For k≥2, D≤(5/4)2^k and 16(5/4)^6<64, so m≥6k+6 suffices. For k=2 the exact cover has genus 12 and only 65 points over the branch values, giving the better bound m≥10.

## Full splitting and exact fifth-power uniformity

The full Galois closure instead has degree A=D!, genus given by 2g_G−2=A(w−1/D−1/h), and at most A/D+A/h+wA/2 points over the branch values. A rational point of this closure away from those values forces complete splitting in GF(Q). This gives 2D distinct derivative inputs and, for even k, attains the elementary upper bound. For k=2, A=120, g_G=29, with 24+40+60=124 points above the branch values. As Q+1−58√Q>124 for Q≥4096, the exact uniformity is 10 for n≥24, even with no unit assumption. For even n<24 the unit condition is 4∤n because ord₅(2)=4. Excluding n=2, the remaining n are 6,10,14,18,22. The five disjoint output pairs in each case are in gold_quintic_count.out (paired inputs differ by XOR 1); a deterministic carryless replay independently checks those lower bounds. The polynomial upper bound closes all five.

## Standard inputs

- Riemann–Hurwitz and the different: https://stacks.math.columbia.edu/tag/0C1B .
- Function-field splitting estimates via the constant field and the Galois closure: G. Micheli, https://arxiv.org/abs/1806.11492 .
- The Hasse–Weil point bound used above is |#C(GF(Q))−Q−1|≤2g√Q for a smooth projective geometrically connected curve. All covers above mean their smooth normalizations.
- The pinned upstream checker has no automatic general-curve bound available in this branch. This paper does not register it as a new axiom or as a kernel-checked result.
