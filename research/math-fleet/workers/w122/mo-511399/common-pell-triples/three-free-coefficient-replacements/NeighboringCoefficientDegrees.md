# Four fixed inputs and neighboring coefficient degrees

Fix four distinct positive rational numbers h₁,…,h₄ and three pairwise distinct rational coefficient polynomials. Suppose their degrees, including multiplicities, are (n+1,n,n), where n≥1. Only finitely many integer parameter values give three distinct positive integral coefficients and a rational square product ∏(1+hᵢAⱼ) at every one of the four inputs. The finite set is effectively computable by the method of FourInputsWithLinearCoefficient.md. The argument applies to arbitrary fixed four inputs, independently of the preceding finite model lists.

We use the ramification count from FourFixedInputsOnCurves.md and the polynomial specialization and effectivity arguments from FourInputsWithLinearCoefficient.md. The adjacent cubic case and its independently verified coefficient identity are in FourInputsThroughCubicDegree.md. The proof below works in all degrees and uses the simultaneous positive specializations only to compare the two lower leading signs.

## The four fibers

Write S={−1/hᵢ}, P(X)=∏(X−s) over s∈S, D=n+1. Denote the largest-degree coefficient by F and the two others by G,H. Assume infinitely many admissible specializations. The normalized multiquadratic component is rational and has two points above infinity. The corresponding cover of the original parameter line has two finite geometric branch points. Indeed deck transformations have exponent two and geometric inertia has order at most two. The degree is either two, with infinity unramified, or four, with infinity ramified, and Riemann–Hurwitz gives two finite branch points in either case.

On the two-pole lift equality in the count of the four F-fibers forces every difference F−G and F−H to have simple zeros, disjoint and unramified at the matched F-values. All finite critical points of F on the original line are simple, and all their values belong to S. These conclusions also follow directly on the original line. Its four F-fibers have at least 4D−2(D−1)=2D+2 odd points. Away from the two branch points each such point must match one of the two other coefficients at that same level. Each difference has degree at most D, so all the inequalities are equalities. In particular the odd points are regular, both differences use their full degrees on simple matched zeros, precisely two F-odd points remain, one at each finite branch point, and the four F-fibers have no higher criticality.

Let m count the common odd level points for G,H with G=H in S. At least 2n+2 odd points occur on each lower map. Outside its D overlaps with F, a lower map can have at most m+2 further odd points, since every odd point away from the branch locus requires a second odd factor at its level. As m≤n and the total number of odd points is even, there are exactly 2n+2 on each lower map and m∈{n−1,n}. The matched F−G and F−H points are odd on the lower map, by the unbranched square products. A G−H odd match is disjoint from both sets. Equality in the lower ramification bound gives only simple critical points over S, so every odd point is regular. Therefore each lower map has exactly n+1−m further unmatched odd points, all in the two-point branch set B. Write A(t)=∏(t−b) over b∈B.

After centering t and scaling all the target values, take F monic and centered. Constants below are nonzero. Factorization by these multiplicities gives
$$
P(F)=c_F A F'^2(F-G)(F-H).
$$

## When the two lower maps share n−1 odd points

Let U be the monic product of these n−1 common points and V=(G−H)/U. Both branch points remain on both lower maps. Hence
$$
 V P(G)=c_G A G'^2(G-F)(G-H),\qquad 
 V P(H)=c_H A H'^2(H-F)(H-G).
$$
At a zero of F−G, first differentiate the F identity and the G identity. The factors P'(F), A, F−H and F'−G' cancel, giving V F'+(c_G/c_F)G'=0. In particular V cannot vanish at such a point. The same calculation holds at H. Thus F−G divides V F'+(c_G/c_F)G', and F−H divides the analogous expression. A constant V gives a nonzero numerator of degree n, too small for a divisor of degree D. If V is linear, normalize it to be monic, absorbing the constant in c_G,c_H. Both quotients then equal D. Subtracting the two identities shows D(G−H) has degree at most n−1, whereas VU has degree n.

## When the two lower maps share n odd points

Each lower map has a single unmatched point from B, denoted by b_G,b_H. Replace A in the two lower numerator factorizations by t−b_G,t−b_H respectively, with V=1. Differentiation as before shows
$$
 (t-b')F'+(c_G/c_F)G'=D(F-G),
$$
where b' is the other point of B from b_G. The coefficient of tⁿ gives b'=lc(G); the analogous computation gives the complementary point for H as lc(H). These two leading coefficients are distinct since G−H has degree n. They have the same sign from joint positivity along an unbounded real tail, before or after the simultaneous scaling. Swap G,H so that r=lc(H)/lc(G) lies strictly between zero and one. The substitution t=lc(G)z and simultaneous division of the maps and levels by lc(G)^D preserve the monic centered normalization and make the lower leading coefficients 1,r.

Put K=D²/[n²(1−r)], S₀=1+r+r², k=−K, l=r²K, and α=−nKS₀. Comparing leading terms in the three factorizations gives c_F=1/D², c_G=−1/[n²(1−r)], c_H=r²/[n²(1−r)]. Differentiation at the n simple G=H matches gives a third identity, whose quotient is fixed by its leading coefficient. The resulting equations are
$$
 (t-1)F'+kG'=D(F-G),\quad 
 (t-r)F'+lH'=D(F-H),\quad 
 k(t-r)G'+l(t-1)H'=\alpha(G-H).
$$

Let f,g,h be the degree j+1 coefficients of F,G,H and b=(j+1)/D. Define
$$
 E=(1-r^3)(n-j)f+[K(nS₀-j)+Dr]g+
 r²[K(nS₀-r²j)-D]h .
$$
Eliminating the degree j coefficients in the three first-order equations gives, for 1≤j≤n−1,
$$
 F_j={\frac{DbE}{(1-r^2)j(D-j)}},\quad 
 G_j=b(f+Kg)+(D-j)F_j/D,\quad 
 H_j=b(rf-r²Kh)+(D-j)F_j/D .
$$
At j=0 the same elimination forces E=0. Start at (F_n,G_n,H_n)=(0,1,r). Suppose f≥0, g≥h≥0 and g>0. Then E>0: in particular nS₀−r²j≥n and Kn>D. The difference G_j−H_j=b[(1−r)f+K(g+r²h)] is positive. In H_j/b after multiplying by j(1−r²), the f coefficient is nonnegative, the g coefficient is K(nS₀−j)+Dr and the h coefficient is r²[K(nS₀−j)−D]. The last two sum to (1+r²)K(nS₀−j)+Dr(1−r)>0. Thus H_j>0 and the invariant descends. At j=0 the strictly positive E is impossible, including the case n=1 when no descent is required.

The companion verifier checks five symbolic polynomial identities and 5,130 descending rows in 540 rational instances. It expands the elimination and sign identities coefficient by coefficient over the integer polynomial ring. The rational checks substitute back into all three original differential equations. The general sign argument above does not depend on the tested instances.

## Two poles, Laurent orders (2,1,1)

For a fixed algebraic coefficient curve with an infinite integral positive specialization set, suppose the normalized square-product component has pole orders (2,1,1) at both punctures. This also gives a contradiction. The two poles are real: otherwise the real locus of the smooth projective curve is compact with no real poles, making all coefficient values bounded. Choose a real parameter u with poles positioned at 0,∞ and use E=u∂/∂u. Each lower map has the form a u+b+c/u. The top map has degree four; its two differences each have four simple, disjoint, regular matched points. On this cover all odd points must pair. Write m for the other lower-map matches. Both lower maps have 4+m odd points over the four levels, so m=0 or 2.

For m=0 both simple critical values of each lower map belong to the prescribed levels. If G has critical levels s₁,s₂, its other two fibers give all four G=F matches. Equality of zeros and pole divisors gives F=G+λ(G−s₃)(G−s₄), and similarly F is quadratic in H. Both deck involutions preserve F. Their product is the dilation by the ratio of the two parameters c/a. The ratios are positive since both critical values are real. A positive dilation preserving nonconstant F has finite order and is the identity. Consequently the two involutions agree and H is affine in G.

For m=2 each lower map has one critical value among the four. Delete its factor from P to form the monic cubics Q_G,Q_H. Matching zero and pole divisors gives
$$
 (F-G)(G-H)=aQ_G(G),\qquad (F-H)(H-G)=bQ_H(H).
$$
Adding, aQ_G(G)+bQ_H(H)=−(G−H)². Comparing terms of order three at both real poles gives the same real ratio lc(H)/lc(G) at both, since the cube map is injective. Subtracting a suitable multiple of G from H now gives a constant. The nonconstant G−H has order one at both poles. The first identity then gives F as a quadratic polynomial in G: the rational function in G displayed there has no finite poles since G attains every finite value away from its poles. In both cases the affine relation and the quadratic in G are defined over Q by interpolation at distinct rational coefficient triples. Taking the integral coefficient G as parameter contradicts the polynomial (2,1,1) theorem in FourInputsWithLinearCoefficient.md.

This conclusion covers the stated algebraic and polynomial families. The existence of one positive integral coefficient triple with six distinct positive integral square-product inputs remains open in this work.
