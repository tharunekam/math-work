# A superlinear incidence requirement for odd period factors of a full cover

Consider a finite inclusion-minimal collection P of distinct odd primes, with one assigned shift residue r_p modulo each p, covering all admissible index pairs of a specified target parity. A point is hit by p when F(s)+F(t)²≡r_p modulo p. Write T_p for the period of the full Fibonacci pair modulo p. Suppose an odd prime q≥7 divides some T_p. Put e=max_p v_q(T_p)>0, and let m count the primes attaining this maximum. Set H_m=1+1/2+…+1/m. Then

    1 ≤ 10 m/q^(4/3) + 96 H_m/(2q^e−1).

In particular m ≫ q^(4/3), with the explicit inequality m ≥ q^(4/3)/20 for q≥1024. Thus any odd prime factor of a period obeys q = O(|P|^(3/4)). If P_max is the largest covering prime, then P_max+1 ≥ m q^e. In fact Brun–Titchmarsh gives P_max ≫ q^(e+4/3) log q as q grows. These bounds are asymptotic structural restrictions on hypothetical full covers. The previously obtained elementary bounds can be stronger for small q.

## The lifted grid

Take D=lcm(6,{T_p : p∈P}), and put d=D/q. The subfamily with v_q(T_p)<e is a proper subset of P. By minimality there is an admissible (s₀,t₀) of the required parity, missed by every prime in this subfamily. On the q² pairs

    (s,t)=(s₀+i d,t₀+j d),  0≤i,j<q,

the subfamily still misses every pair, since its periods divide d. The parity conditions also persist, since 6 divides d. The m remaining primes must cover the grid.

For a prime p with v_q(T_p)=e, one has p≥7 and p≠q. Indeed T_3=8 and T_5=20, while for any p≥7 the Fibonacci characteristic roots are distinct. In a splitting field write w²=5, α=(1+w)/2, β=−α^(−1). When the roots are defined over F_p, T_p divides p−1. Otherwise α^p=β and α^(p+1)=−1, so T_p divides 2(p+1). Hence p=2j q^e±1 for some j≥1. The eigenvalue α^d has order q. This follows from the order q of the d-th power of the companion matrix and β^d=α^(−d) since d is even.

Let x=α^s and y=α^(2t). As i,j vary, these coordinates range bijectively over x₀ μ_q × y₀ μ_q in the algebraic closure. Fix ε_s=(−1)^(s₀) and ε_t=(−1)^(t₀). The Binet identities turn the hit condition into

    y + y^(−1) + A x + B x^(−1) = C,
    A=w, B=−w ε_s, C=5 r_p+2 ε_t.

Here A,B are nonzero and AB=−5 ε_s ≠1 in characteristic p≥7.

## The torus curve

Work over an algebraically closed field of characteristic p. The curve is irreducible. Indeed its equation, after multiplication by y, is a monic quadratic with constant term 1 in the Laurent ring K[x,x^(−1)][y]. A nontrivial factorization would be into monic linears with roots in this ring whose product is 1. Those roots have the form a x^j and a^(−1)x^(−j). Comparing the x and x^(−1) coefficients would give j=±1 and AB=1. Localizing in y preserves irreducibility.

The x and y functions are multiplicatively independent modulo constants on the curve. Otherwise the irreducible curve would be a component of a monomial level set x^a y^b=c, and every component of such a set in the two-dimensional torus is binomial. The defining irreducible polynomial has four distinct nonconstant Laurent monomials. This also rules out any one-parameter torus coset on which the shift is constant in these coordinates.

The closure in P¹×P¹ has bidegree (2,2), so both coordinate functions on the normalization have degree 2 and the geometric genus g is at most 1. The boundary consists precisely of the four corners (x,y) in {0,∞}². Each is a smooth point, as one checks by reversing the appropriate coordinates in

    x y² + A x² y − C x y + B y + x = 0.

At any corner the local polynomial has a nonzero linear term in each variable because A and B are nonzero. Thus the zero and pole set S of the coordinate functions consists of these four points on the normalization and χ=|S|+2g−2≤4.

## Applying the gcd bound in positive characteristic

In Corvaja and Zannier, Theorem 2, take the smooth projective normalization and the two rational functions U=(x/x₀)^q, V=(y/y₀)^q. Their degrees are 2q. They are multiplicatively independent modulo constants; their differentials are nonzero because p does not divide their degrees. Every torus point on the coset grid lifts to at least one point of the normalization at which U−1 and V−1 have positive orders. Counting each such affine point once is bounded by the theorem's sum of minimum orders, even at a singular affine point. The resulting bound on the number N_p of hits is

    N_p ≤ max(3 (2·(2q)²·χ)^(1/3), 12(2q)²/p)
        ≤ max(10 q^(2/3), 48 q²/p).

The theorem holds in positive characteristic and we can work over the algebraic closure of F_p. In particular the nonsplit Fibonacci primes also satisfy this estimate.

Summing over the m primes gives q² ≤ 10m q^(2/3) + 48 q² ∑_p 1/p. Since each p is one of 2j q^e±1 and all primes are distinct, their reciprocal sum is at most 2 H_m/(2q^e−1). For each sign, the j-th eligible denominator is at least j(2q^e−1). This proves the displayed inequality.

If m≥q^(4/3) the explicit conclusion is immediate. Otherwise H_m≤1+(4/3) log q. For q≥1024 one has 96(1+(4/3)log q)/(2q−1)<1/2. The left side decreases there, and log 1024<7 verifies the initial value. This leaves m≥q^(4/3)/20. The finitely many smaller primes are absorbed into the absolute implied constant.

Finally, the number of available positive integers at most P_max of the two permitted forms is at most 2 floor((P_max+1)/(2q^e)). This gives P_max+1≥m q^e. For the logarithmic improvement put Y=P_max/q^e. The elementary count already gives Y ≫ q^(4/3), so log Y ≫ log q. Brun–Titchmarsh in the two classes ±1 modulo q^e gives m ≪ P_max/(φ(q^e) log Y) ≪ Y/log Y, as φ(q^e)≥(6/7)q^e. Combining the bounds gives the claim.

This is a paper proof. Its hypotheses require an entire periodic covering and inclusion-minimality. A finite list of sampled shifts alone need not yield a surviving full grid.

P. Corvaja and U. Zannier, “Greatest common divisors of u−1,v−1 in positive characteristic and rational points on curves over finite fields,” J. Eur. Math. Soc. 15 (2013), 1927–1942, Theorem 2. https://doi.org/10.4171/JEMS/409
