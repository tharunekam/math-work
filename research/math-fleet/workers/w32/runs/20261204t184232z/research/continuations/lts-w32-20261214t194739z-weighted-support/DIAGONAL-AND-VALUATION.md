# Diagonal support capacity and non-strict circle determinant

Research only; continuation of the exact affine-line supports from generation 186. In all formulas E=Z[omega], N(x+y omega)=x²−xy+y². Let p_i be distinct split primes, with one chosen projection l_i modulo p_i and common offsets c_i. T(x) is the exact subset of chosen lines containing x. P_T is their product. The cell X_T lies in one coset of the ideal I_T=∏_{i∈T}ker(l_i), which is principal in the Euclidean Eisenstein ring, and has generator g_T of norm P_T. All distances considered below are actual positive squared mixed labels, not integer envelopes.

## Diagonal support aggregation (no diameter assumption)

For every target support T for which the opposite color has an occupied S⊇T, choose one fixed opposite pin a_T in that cell. Every target b in X_T has a_T−b∈I_T, so z=(a_T−b)/g_T∈E is injective in b and N(z)=L/P_T. For fixed L the pinned multiplicity in X_T is at most r_E(L/P_T), interpreted as zero for noninteger quotient. Here r_E(q)=6∏_{p≡1 mod 3}(v_p(q)+1) if each inert prime exponent is even, and zero otherwise. This follows directly from unique factorization, the six units, one ramified prime above 3, and the two independent conjugate exponents at each split prime. It is ≤6τ(q). Offsets do not matter because the difference belongs to I_T.

Let M be the sum of target quotas over the eligible T. Count each target once using its chosen pin. For the complete actual palette D, define

    C(L) = ∑_{T eligible, P_T | L} r_E(L/P_T).
    M ≤ ∑_{L∈D} C(L) ≤ K max_{L∈D} C(L).

Thus K≥ceil(M/max C). This exact necessary capacity includes overlap of label classes, and applies to unequal quotas, partial support and both colors. For all eligible supports of size h, if X bounds L and r is the largest possible number of selected primes dividing an integer ≤X, then

    K ≥ M/[6 binom(r,h) max_{1≤u≤X/P_min} τ(u)],

where P_min=min P_T over eligible supports. If X<product of h+1 smallest selected primes then r≤h; each diagonal distance can be used for at most one T, and the binomial loss vanishes. No assumption on cell diameter or chosen pin location is needed.

More precisely, let J={i:p_i|L}, e_i=v_{p_i}(L), and let V be the representation factor from split primes outside the selected pool (including the unit factor 6, with zero if an inert valuation is odd). The sum over **all** h-subsets T⊆J is exactly

    V ∏_{i∈J}(e_i+1) · e_h((e_i/(e_i+1))_{i∈J}),

where e_h denotes the elementary symmetric polynomial. This follows by expanding ∏ over selected exponent choices after subtracting one from the exponents in T; it is an upper bound for partial eligible supports. There is no implied attainability of all those representations as points in X_T.

Growing-h consequence: suppose X<product of h+1 smallest selected primes, p_(h+1)≤(log N)^C for fixed C, and M≥δN where N=max(m,n) and δ>0. Since P_min≥product of h smallest primes, X/P_min<p_(h+1). The standard elementary divisor bound τ(u)=exp(O(log u/log log u)) gives max τ(u)=(log N)^{o(1)} uniformly. Therefore K≥δN/(log N)^{o(1)}, stronger than the root-scale lower bound, even when h≫sqrt(log N), and without the earlier Hall diameter condition. For completeness the weaker subpower divisor estimate suffices: for each η>0, τ(u)≤C_η u^η, because for primes p≥2^{1/η}, a+1≤2^a≤p^{η a}; for the finite smaller primes the maximum of (a+1)/p^{η a} is finite. Take η arbitrarily small. If the matched mass is only δ times the smaller color, for fixed H and m=floor(N/H) this still rules out the epsilon/H certificate. This says nothing when supports are disjoint, or p_(h+1) grows too fast, or label height admits many extra primes.

## Valuation-sensitive affine circle determinant

Fix pin a in exact support S and three distinct targets b,c,d in the same T at actual distance label L. At every p_i∈T, c−b and d−b lie on the same homogeneous kernel line modulo p_i, so p_i divides their integer coordinate determinant Δ=det(c−b,d−b).

At p∈T\\S the first split coordinate u=l_i(b−a) is a unit modulo p, and all three u coordinates agree modulo p. Lift the split roots of x²+x+1 to mod p^k (the roots are simple since p≠3). In these split coordinates (u_j,v_j) of b−a,c−a,d−a, u_j v_j=L and u_j are units. The exact identity after multiplying by u_1u_2u_3 is

    det((u_2−u_1,v_2−v_1),(u_3−u_1,v_3−v_1)) u_1u_2u_3
      = L (u_2−u_1)(u_3−u_1)(u_3−u_2).

Check by expansion or substitute v_j=L/u_j. The coordinate change determinant is the difference of the split roots, a unit modulo every p^k. The three u differences are divisible by p. Thus p^{v_p(L)+3}|Δ, regardless of whether p divides L. Multiplication over all coprime selected primes gives

    P_T P_(T\\S)^2 · ∏_{i∈T\\S} p_i^{v_p(L)} | Δ.

This is strictly stronger than the unweighted angular divisor whenever a label has omitted-prime divisibility. Three distinct points on a real circle are noncollinear, so Δ≠0. For a k-point actual fiber, k≥3, cyclically ordered angles have successive half-gaps summing to π. For each consecutive triple, |Δ|=(8/√3)L sin(α)sin(β)sin(α+β) (ordinary geometric doubled area divided by √3/2). Use sin ≤ argument, product ≤ (α+β)^3/4; some consecutive pair has α+β≤2π/k. Hence

    k³ D ≤ (16π³/√3)L < 287 L,

where D is the displayed determinant divisor. The exact integer relaxation k³D≤287 L is safe (16π³/√3<287). Also the general triangle determinant maximum ≤3L follows from the maximum equilateral triangle doubled area =3√3 L/2. Consequently D>3L forces k≤2. These bounds hold for any actual L and do not depend on an assumed strict fingerprint. Use them only as upper capacities on actual same-cell fibers. They do not produce a positive construction.

## Review checks

The determinant sign in the polynomial identity is checked directly by the accompanying independent integer expansion. The quotient representation proof counts targets once, not edges from all pins. When r=h, uniqueness of the selected support follows from the *height* condition, not from an unsupported exact gcd assertion. The bound is not claimed for disjoint support families. The angular constant uses the Eisenstein-coordinate area conversion, not Gaussian coordinates. Exact experiments and a separate replay are preserved in this continuation. No historical novelty or official root solution is claimed.
