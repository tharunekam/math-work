# Endpoint parity for translation-independent cancellation

Let a finite collection of directed paths have integer labels. Suppose their total translated adjacency cost vanishes identically as a rational function of t. The cost of a→b is 1/[(a−b)(2t+a+b)], with distinct endpoints. For every integer S, clearing the denominators and evaluating at t=−S/2 shows that the edges of sum S satisfy ∑1/(a−b)=0.

Set e(x)=1 when x is even and e(x)=0 when x is odd. At even S each edge contributes e(a)−e(b)=0. At odd S write d=a−b, which is a signed odd integer. Define χ₄(d)=1 for d≡1 mod 4 and χ₄(d)=−1 for d≡3 mod 4. Since a=(S+d)/2,

[
e(a)-e(b)=(-1)^a=(-1)^{(S+1)/2}\chi_4(d).
]

The inverse of every odd class modulo 4 equals itself, and χ₄(d)≡d mod 4. The reciprocal identity at S can be reduced modulo 4 because all its denominators are odd. It yields ∑χ₄(d)≡0 mod 4. Summation over all S and telescoping along each path gives

[
\#\{\text{even starting endpoints}\}-
\#\{\text{even final endpoints}\}\equiv0\pmod4.
]

For two paths the difference lies in [−2,2], so it is exactly zero. In particular, with chains from A to 0 and g to B, e(A)+e(g)=e(0)+e(B). If g is even, A and B have the same parity. If g is odd, A is even and B is odd. Consequently the new gap |A−B| and the old gap g always have the same parity. For consecutive old and new endpoints the new source A is the even one. These conclusions have no jump bound and permit arbitrary parity changes inside each chain.

## Classification of additive vertex potentials

On all integer translates, the preceding invariant accounts for every conservation law obtained by summing differences f(a)−f(b) over edges, where f takes values in an abelian group. For conservation in every legal midpoint group, f must be 2-periodic and the difference between its values on even and odd labels must have order dividing four.

Let T be the invertible shift on two-sided label sequences, X=T+T⁻¹ and Qᵣ=Tʳ−T⁻ʳ. An integer-midpoint motif of signed radii r imposes the operator relation (∑Qᵣ)f=0. Write Qᵣ=Q₁Pᵣ(X), where P₁=1, P₂=X and Pᵣ₊₁=XPᵣ−Pᵣ₋₁. The valid radius patterns (2,−3,−6), (1,−2,−3,−6) and (3,−4,−12) have reciprocal sum zero. Subtracting the first two operator relations gives Q₁(1−2X)f=0. The first and third relations also annihilate Q₁f by P₂−P₃−P₆ and P₃−P₄−P₁₂.

In the ring ℤ[X]/(1−2X)=ℤ[1/2], these last two polynomials take the values 7/32 and 487/2048. The numerators are coprime, so the three polynomials generate the unit ideal in ℤ[X]. Thus Q₁f=0, which means f(j+2)=f(j) for every j. Finally the odd-difference identity 1/3−1/5−1/9−1/45=0 gives a midpoint group whose signed difference between even and odd source counts is four in absolute value. Conservation forces four times (f(even)−f(odd)) to vanish. Conversely the mod-4 flux congruence above proves that every function meeting these two requirements is conserved. This classification concerns additive vertex potentials for all translated midpoint groups.

## Independent weights for incoming and outgoing slots

The classification also covers invariants of the more general form ∑[U(a)+V(b)] for directed edges a→b, with independent abelian-group weights for the two incidence slots. Suppose every legal midpoint group contributes zero at every integer translate. Subtracting the equation for the reversed group from its original equation shows that f=U−V is a conserved vertex potential, hence 2-periodic by the preceding calculation.

Subtract the equations for signed radii (2,−3,−6) and (1,−2,−3,−6) at the same center h. Their radius-2 contributions differ by f(h−2)−f(h+2)=0. Consequently U(h+1)+V(h−1)=0. The reverse-group equations likewise give U(h−1)+V(h+1)=0. It follows that V(j)=−U(j+2) and U(j+4)=U(j).

For any signed even-midpoint radius r the contribution is now U(h+r)−U(h−r+2). It vanishes when r is odd. It equals U(h)−U(h+2) when r≡0 mod 4 and its negative when r≡2 mod 4. Use the legal identity 1/3=1/4+1/18+1/36. Its two radii divisible by four and one radius congruent to two force U(h)−U(h+2)=0. Thus U is 2-periodic and V=−U. The odd-difference group used above forces 4(U(even)−U(odd))=0. Consequently the endpoint parity flux describes all translation-uniform additive abelian-group invariants of directed incidence slots, including those that initially treat the two slots separately.
