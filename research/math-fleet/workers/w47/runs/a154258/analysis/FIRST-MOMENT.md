# A first-moment formula in every fixed arithmetic progression

Let R(n) count ordered triples of indices and odd primes in the exact A154258 statement. Write φ=(1+√5)/2 for the golden ratio and ϕ(q) for Euler's totient. Fix q≥1, a residue r modulo q, and a positive period T of the Fibonacci pair modulo lcm(2,q). Such a period exists because (a,b)↦(b,a+b) is invertible on the finite set of residue pairs. Take C(q,r) to be the number of ordered pairs (i,j) modulo T for which at least one of F_i,F_j is odd and gcd(r−F_i−F_j²,q)=1. All index restrictions in the original problem begin at 2. A choice of starting indices in a complete periodic block gives the same C.

The following is a mathematical derivation. It has no Lean receipt.

## Mean and local obstruction

For fixed q and r,
```math
\sum_{n\le X,\ n\equiv r\ (q)}R(n)
=\frac{C(q,r)}{2T^2\varphi(q)(\log\phi)^2}\,X\log X+o_q(X\log X).
```
If C(q,r)=0 the left side is O_q((log X)²). If C(q,r)>0, arbitrarily large n in that residue class have arbitrarily many representations, even when only distinct prime summands are counted. This is a first-moment conclusion. It leaves open the existence of individual n with zero representations.

## Proof of the constant

Binet's formula gives log F_s = s log φ + O(1) for s≥2. Thus each specified index residue modulo T occurs (log X)/(T log φ)+O(1) times with F_s≤X, and (log X)/(2T log φ)+O(1) times with F_t²≤X. For a fixed admissible pair of indices write u=F_s+F_t². Summing R in the class counts odd primes p≤X−u in the residue r−u modulo q. For a non-reduced residue, any such p divides q, so these pairs contribute O_q((log X)²) in total. For each reduced residue, the prime number theorem for fixed arithmetic progressions gives π(X;q,a)∼X/(ϕ(q)log X), uniformly over the finitely many reduced residues for this fixed q. Removing the prime 2 costs at most one per index pair.

Ignoring the coupling constraint u≤X and using π(X;q,a) bounds from above yields the displayed leading coefficient. For a matching lower bound, retain only F_s≤X/(2 log X) and F_t²≤X/(2 log X). They still give the same leading count in every index class because log(X/(2 log X))∼log X. Every such shift is at most X/log X, so the count of primes up to X−X/log X has the same leading term. Lower and upper bounds agree. If C=0, only the non-reduced contribution remains.

For q=2 we can take T=3. For odd r both Fibonacci values must be odd, giving C=4. For even r exactly one must be odd, again C=4. Each parity therefore contributes (2/(9(log φ)²)+o(1))X log X. For either fixed orientation of an even representation the coefficient is 1/(9(log φ)²). Equality of the first moments does not imply equality of the representation sets. The finite orientation census records explicit exceptions.

## Distinct prime summands

Take one supported index pair (i,j) modulo T and restrict s and t to those residue classes. Put L=log X/log φ. Use (3/4)L ≤ s ≤ (7/8)L and (1/8)L ≤ t ≤ (1/4)L. These rectangles contain ≫_T (log X)² pairs. The F_s differ from one another by ≫ X^(3/4), whereas all F_t² are O(X^(1/2)). For large X the intervals of shifts coming from different s are disjoint, and the squares for a single s strictly increase. Thus the shifts are pairwise distinct. They are also all o(X). For each such shift the fixed supported prime residue supplies ≫_q X/log X odd primes in [X/2,3X/4]. Each resulting n lies in [X/2,X] and in the prescribed progression. By pigeonholing there is such an n with ≫_(q,T) log X representations; the associated primes are distinct because the shifts are distinct. This reasoning works on every sufficiently large dyadic interval.

[Prime number theorem for arithmetic progressions, MIT 18.785](https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_pset9.pdf) · [Primary sequence and representation convention](https://oeis.org/A154258)
