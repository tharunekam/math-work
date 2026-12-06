# Multiple positive inputs in the split square class

Let U_j be the classical Chebyshev polynomial of the second kind with U₀=1 and U₁(z)=2z. By FixedSplitSquareClass.md, the coefficients Q at a prescribed x>0 are Gₙ(x)=(x+1)Uₙ₋₁(2x+1)². The double-angle sine formula gives Gₙ(x)=U₂ₙ₋₁(√(x+1))²/4. Index one gives x=Q−1.

**Theorem.** For every fixed pair of different indices n,k≥2 there are only finitely many positive integer pairs x,y with Gₙ(x)=Gₖ(y). This includes every common squarefree class of x+1 and y+1. At equal indices strict monotonicity gives x=y.

## Proof

Set m=2n−1<N=2k−1 after exchanging the indices. Take the smooth projective normalization C of U_m(Z)=U_N(W) over the complex numbers. Each odd U_j has j simple real roots in (−1,1), so its j−1 critical points are simple and real. Differentiating U_j(cosθ)=sin((j+1)θ)/sinθ gives, at a critical point Z,
$$
U_j(Z)^2=(j+1)^2/[(j+1)^2(1-Z^2)+Z^2].
$$
The absolute critical value determines |Z|, and opposite critical points give opposite nonzero values by oddness and the simplicity of the roots. All finite critical values are therefore distinct. The finite branch loops of the connected polynomial cover act by transpositions and generate its monodromy, yielding the full symmetric group.

The joint monodromy is a subgroup of S_m × S_N surjecting onto both factors. The kernel of its projection into S_m is normal in the second factor and cannot be trivial since N!>m!. With N≥5, it contains the alternating group A_N. This gives transitivity on pairs of sheets by moving the first coordinate and then adjusting the second. The fiber product is geometrically irreducible.

Write p=gcd(m,N) and let s≤m−1 count shared finite critical values. The degree-N map C→P¹_Z has total finite ramification m(N−1)−2s. At a critical value shared by both polynomials, the ordinary node has two unramified branches after normalization, removing two of the usual contributions. At infinity the local power orders m and N give p branches and total ramification N−p. Riemann–Hurwitz gives 2g(C)=(m−1)(N−1)−p+1−2s. The simultaneous sign involution has at most p+1 fixed points: the smooth point (0,0) is its only possible finite fixed point. The quotient is birational to Gₙ(x)=Gₖ(y), since the coordinates Z²−1 and W²−1 have exactly two generic compatible lifts differing by simultaneous sign. Its genus is at least [(m−1)(N−3)−2(p−1)]/4. This equals one at m=3,N=5. For N≥7, use p≤m to obtain at least (m−1)(N−5)/4≥1. Siegel's theorem gives finiteness of the integral pairs.

Dujella and Tichy established an earlier finiteness theorem on unequal ordinary second-order recurrence polynomials evaluated at integers. The sign quotient above handles both square-root arguments simultaneously, with their common squarefree class varying. [Dujella and Tichy, *Q. J. Math.* 52 (2001), 161–169](https://doi.org/10.1093/qjmath/52.2.161)

If x≠y are fixed instead, a common parameter forces x+1,y+1 to have the same squarefree class d and Q=dM². Thus 1+4dxM² and 1+4dyM² are squares. Theorem 1.2 of Bennett–Cipu–Mignotte–Okazaki gives at most two positive M. For d=1 the system u²−xz²=v²−yz²=1 also has z=1, distinct from the even values z=2M for these parameters. Therefore when d=1 at most one common Q exists. If y+1=Gₙ(x) in this case, Q=y+1 already uses that possibility. [Bennett et al., *Acta Arith.* 122 (2006), 407–417](https://personal.math.ubc.ca/~bennett/BeCiMiOk.pdf)

## Numerical comparison

For every squarefree d≤1000, every 1≤t≤1500 with dt²>1, and every 2≤n≤80 compare M=tUₙ₋₁(2dt²−1) across the whole list at that d. The verifier compared 72,047,921 values on 608 classes; none collided even in the two-modulus fingerprint. Every modular collision would have been directly checked over the integers. This bound on d,t,n is specific to the numerical comparison.
