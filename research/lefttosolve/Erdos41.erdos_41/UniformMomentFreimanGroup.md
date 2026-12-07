# The integral Freiman group of an h-moment curve over every sufficiently large field

Let h≥2, ℓ=h+1, K=F_q, p=char K>ℓ, and q>64(ℓ!)². On Γ_h={(x,x²,…,x^h):x∈K}, let M be the free abelian group on labels e_x modulo all integral relations from two ℓ-term sums on Γ_h, allowing repetitions. The map

    e_x ↦ (1,x,x²,…,x^h)

induces an isomorphism M≅ℤ⊕(K,+)^h. In fact, the affine parameter orbit of a single relation between disjoint ℓ-sets presents this entire integral group. Among uniformly sampled ordered squarefree balanced pairs this holds with probability 1−O_h(q^(−1/2)). There is no condition on p modulo ℓ. For comparison, the universal Freiman-h group is free of rank q, by Newton identities in characteristic p>h. The jump from h to h+1 therefore loses every nonconstant torsion-free function. The explicit threshold here is only sufficient. The separate circle proof gives the result for h=3 in every characteristic p>3, including small q.

## Detecting a mixed Frobenius power

Write a monic polynomial of degree ℓ as X^ℓ+c₁X^(ℓ−1)+⋯+c_hX+t. If it splits completely with roots x₁,…,x_ℓ, denote their m-th power sum by P_m(c,t). Newton's identities give a polynomial of weighted degree m with weight i on c_i, and ℓ on t. In particular deg_t P_m≤⌊m/ℓ⌋. Its coefficient at t to the first power is a nonzero polynomial in c of ordinary degree ≤m−ℓ whenever m≥ℓ and p∤m. Indeed the reversed polynomial is F(z)=1+c₁z+⋯+tz^ℓ and −zF'(z)/F(z)=Σ_(m≥1)P_m z^m. Differentiating with respect to t gives −z(d/dz)(z^ℓ/F(z)). Thus ∂_tP_m(c,0)=−m[z^(m−ℓ)](1+c₁z+⋯+c_hz^h)^(−1), which is nonzero on restriction to c₂=⋯=c_h=0 as a formal polynomial.

Consider powers m=ℓ or m=1+p^j, with 1≤j≤n/2, where n=[K:F_p]. In this range m≤max(ℓ,1+√q)≤2√q. The number of coefficients c for which the displayed derivative vanishes is ≤(m−ℓ)q^(h−1) by the polynomial zero bound. If every ℓ-term moment collision preserved the m-th power, then in each remaining fibre c all constants t giving a split squarefree polynomial would give the same P_m(c,t). There could be at most m/ℓ such constants since P_m(c,t) is nonconstant. Bad fibres allow at most q constants each. Hence at most 2m q^h ≤4√q q^h monic squarefree split polynomials could occur. Their actual number is binom(q,ℓ)≥q^ℓ/(2ℓ!), since q≥ℓ(ℓ−1) and ∏(1−i/q)≥1−Σi/q≥1/2. The threshold on q contradicts this bound. Thus some two ℓ-sets of distinct parameters have the same first h moment sums and different m-th power sums. The two sets are disjoint because their monic root polynomials have the same nonconstant coefficients and different constant terms. For n/2<j<n, applying the p^(n−j) automorphism to values exchanges the discrepancy in exponent 1+p^j with that for 1+p^(n−j).

## One relation suffices

Let D={ℓ}∪{1+p^j:1≤j≤⌊n/2⌋}. Simultaneously exclude every coefficient vector c with vanishing first t-coefficient for any m∈D. The number of split polynomials lost is at most q^h Σ_(m∈D)(m−ℓ)≤(5/4)√q q^h, since the positive p-powers form a geometric series and p≥5. In a remaining fibre, start with any split constant t₀. At most Σ_(m∈D)⌊m/ℓ⌋ constants t can have P_m(c,t)=P_m(c,t₀) for at least one m. This sum is at most √q: use ℓ≥3, ℓ≤√q, ⌊n/2⌋≤√q/2 and Σp^j≤(5/4)√q. If no joint witness existed, the total squarefree split count would therefore be ≤(9/4)√q q^h, again impossible. One pair of disjoint ℓ-sets distinguishes every m∈D. Its affine orbit remains h-balanced.

For the probability assertion, let k_c be the number of squarefree split polynomials at c. The total number of ordered balanced pairs (including the diagonal) is Σ k_c² ≥binom(q,ℓ)²/q^h ≥q^(h+2)/(4(ℓ!)²). For each m, bad c and good c respectively contribute at most (m−ℓ)q^(h+1) and (m/ℓ)q^(h+1) ordered pairs agreeing also in P_m. Summing over D gives a bad proportion at most 9(ℓ!)²/√q. The estimate can be used at any fixed h as q grows.

## All characteristic-p functions

Let V be the K-vector space of functions f:K→K whose ℓ-term sums agree on the affine orbit of the joint witness. This is the possibly larger dual for a presentation using just that orbit. Constants belong to V. The binomial theorem shows that the full affine parameter group preserves V. Represent f by its unique polynomial of degree ≤q−1 and subtract its constant term. Averaging multiplicative translates against each character of K* isolates every monomial with nonzero coefficient; the positive exponents 1 through q−1 represent distinct characters. For each admitted degree d, translation X→X+1 and another character projection show every positive p-shadow degree of d is admitted, by Lucas' theorem. Here e is a p-shadow of d when every base-p digit of e is at most the corresponding digit of d. Frobenius of function values also preserves V.

A digit ≥ℓ would therefore admit X^ℓ after taking a Frobenius conjugate. Two nonzero digits at distinct positions would admit some X^(1+p^j). Both are impossible by the splitting argument. Conversely all powers X^(r p^j) for 1≤r≤h and 0≤j<n belong to V. Thus V is precisely the constant plus arbitrary F_p-linear functions of the h coordinates, and its dimension over K is 1+hn. Equivalently the dimension of M/pM over F_p is 1+hn. The natural map to ℤ⊕K^h is onto: otherwise a nonzero F_p-linear functional on K^h, expressed as an F_p-linearized polynomial in the h monomials, would vanish on Γ_h. The monomials X^(rp^j) are distinct of degrees <q, ruling this out.

## From visible scalar functions to exact integral torsion

Let E=ker(M→ℤ), the group of degree-zero elements. It is generated by the e_x−e_y. Take the joint disjoint squarefree collision above with coefficients ±1, translate one positive role to zero, then apply all dilations centred at a fixed x. Summing these q−1 identities gives q e_x−Σ_z e_z=0. Thus qE=0, and E is a finite p-group. This alone would permit longer cyclic p-power factors.

Let I be the augmentation ideal in ℤ[(K,+)], acting by translations. Then E=IM. On M/pM every (h+1)-fold product of translation differences acts by zero. To see this, pair with every function in V; all are polynomials of additive degree at most h on the F_p-vector space K. An ordinary r-th power of a linear function has additive degree ≤r, as do its Frobenius conjugates. Dual functions separate M/pM. Since M=ℤe₀⊕E, this implies I^(h+1)M⊂pE.

For each translation T, set U=T−1. The identity (1+U)^p=1 gives pU∈pI²+I^p. Applying to M yields pE⊂pIE+I^p M. Since p≥h+2, I^p M⊂p I^(p−h−1)E⊂p I E. Consequently pE=I(pE). On finite p-primary E the ideal I is nilpotent: modulo p it has n generators T_i−1 of p-th power zero, so I^(n(p−1)+1) lies in the ideal (p) of the group ring. Iteration kills E because p^n E=0. It follows that pE=0, as required. For the presentation restricted to the single orbit, the surjection E→K^h is now an isomorphism by the dimension computed above. Adding all other balanced relations preserves its isomorphic image. This argument is why no special ideal collision on a prime-field affine line is needed.

## Integer distortion persists after deleting a fixed fraction

Put r=q−|S| and suppose r<q/(2ℓ−1)². Every real Freiman-ℓ assignment on Γ_h(S) is constant, as is every assignment into a torsion-free abelian group. Choose the disjoint squarefree template above; its 2ℓ coefficient magnitudes are all one. The two-transitive affine orbit identity in [the erasure proof](RobustMomentFourDistortion.md) shows that the total squared error of its surviving affine copies, for any assignment f on S, is at least

    2ℓ [q−(2ℓ−1)²r] Σ_(x∈S) |f(x)−mean_S f|².

If the labels form an integer B_h set and r≤(1/(2ℓ−1)²−ε)q, at least one surviving collision has error ≥c_(h,ε) q^h. Indeed the middle half of the sorted |S| labels makes Ω_h(q^h) distinct h-sums lying in h times that interquartile span. Both outer quartiles give variance Ω_h(q^(2h)); the number of affine copies is at most q(q−1). If the labeling span is at most Dq^h, a positive fraction of all copies incur errors on this scale by comparison with the maximum possible ℓDq^h.

These finite field conclusions identify precisely what exact extra-order relations a torsion-free lift must lose. They do not decide existence of an infinite integer B₃ sequence with a cubic upper bound.
