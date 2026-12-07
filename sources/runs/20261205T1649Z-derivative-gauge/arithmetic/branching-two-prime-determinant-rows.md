# The genuine two-prime determinant and the corresponding progression

Assume bounded upper symmetric density of the ordinary Euler law at a real interior x. At an actual positive label j write R_j=φ(j)/j>x, T_j=(R_j−x)⁻¹, e_j=j/T_j, z_j=log T_j and V_k(j)=(log j/z_j)^k/(e_j z_j²), for each fixed integer k≥0; U_j=V_1(j)+V_0(j)/4. In a true increasing prime path B→A=Br→m=Brp put q=1+xT_B, u=r−q>0, v=p−Q_A>0, with P⁺(B)<r<p. Take q sufficiently large. The integer g=gcd(rp,r+p−1) is r if p≡1 modulo r and is 1 otherwise, since p>r implies p does not divide r−1.

For every fixed C>0 and any subset of this grandparent's pairs with

    0<v≤C(g/r)²,                                                       (1)

the sum of V_k(m) is at most a constant depending only on x,k,C times the largest individual weight in that same subset, with zero for the empty subset. In particular it is O_(x,k,C)(1/log(2B)) without any bound on parent height or terminal horizon. This covers every fixed bounded v range when r divides p−1, and the entire v≤C/r² range otherwise. Siblings and incomparable first children retain their full multiplicities and weights.

For every genuine parent A with largest prime r and every K≥1, one also has

    Σ_{p prime, p≡1 mod r, K≤p−Q_A≤T_A} 1/(p−Q_A)
                  ≤ 1/K + O_x(log(2r)/r).                             (2)

Consequently, at a finite positive derivative the true congruence edges in (2) through child horizon X have total weight ≤(O_(x,k)(1/K)+o(1))S_k(X), where S_k is the original horizon sum of V_k. First fix K then let X grow. The bound likewise holds for U, and growing lower thresholds give o(S_k) by comparison to every fixed K. Combining (1) and (2) resolves the large-offset part of this congruence class globally and gives a sparse branching row for its bounded part.

## The rational attached to an actual pair

The exact recurrence gives Q_A=q+q(q−1)/u, p=q+q(q−1)/u+v and e_m=e_Buv. For 0<u<1 there is at most one r and then at most O_C(1) choices of p by (1). For u≥1, p>r=q+u and v≤C imply u²<q(q−1)+Cu. Hence u≤q+O_C(1) and r≍_C q including when u is comparable to q; p≪_C q².

In the latter case reduce s/t=rp/(r+p−1) to lowest positive terms, with t=(r+p−1)/g. Its value determines the unordered pair since R_(rp)=1−1/(s/t) and distinct squarefree Euler ratios are distinct by cancelling common primes and taking the largest differing prime. The strict ordering p>r restores the ordered pair. Exactly,

    rp−q(r+p−1)=uv,                 u(r+p−1)=r(r−1)+uv.

Thus s/t>q and, on writing a=1/[t(s/t−q)], we obtain

    a=g/(uv),       t²(s/t−q)=v[r(r−1)+uv]/g² = O_C(1).               (3)

The bound uses v≤C(g/r)², u≪_C r and g≤r.

For any dyad T≤a<2T, (3) gives t≤C'a≤2C'T. At most one of its reduced rationals can have t<T: two denominators t₁≤t₂<T give one-sided gaps from q at most 1/(Tt₁) whereas the distance between the distinct fractions is ≥1/(t₁t₂)>1/(Tt₁). The rest all lie in (q,q+1/T²] and have spacing ≥1/(4C'²T²). Therefore each dyad has O_C(1) pairs. Moreover t≪_C q² for all pairs. Choose T₀=C''q² larger than every denominator. The one-sided gap argument bounds the entire set with a≥T₀ by one, without any upper bound on a.

Apart from this potential outlier, a≳_C t≥1 and a≪_C q². The exact child scale T_m=T_B rp a/g then lies between c_(x,C)q² and C_(x,C)q⁶, and log m≍log B+log q. Uniformly on this remaining set,

    V_k(m) ≍_(x,k,C) [(1+log B/log q)^k/(e_B log²q)] a/g.

Split into g=1 and g=r. In the second class g≍_C q. The dyadic multiplicity and a geometric series bound the sum of a by a constant times its maximum in any subset of each class. Hence the same maximum comparison holds for V_k. Restoring the possible outlier and the O_C(1) pairs with u<1 preserves the comparison. For every pair T_m→∞ with q, since p>q, Q_A=p−v, v≤C and T_m=pT_A/v. The individual cylinder bound V_k(m)≪_(x,k)1/log(2m) of omitted-primorial-successor-rows.md (blob 875753f5af56c5139f16110d126b74f313790aa6) concludes the proof of (1).

## The same congruence at larger offsets

Until v=r², the progression spacing is r, even without primality. Its first term costs ≤1/K, and the rest cost O(log(2r)/r) by summing 1/(jr) up to O(r) indices. For v≥r² use dyadic intervals [D,2D) starting at r², ignoring K. Interval Brun–Titchmarsh modulo r gives O(D/[(r−1)log(D/r)]) primes per interval. After division by D the sum through T_A is O((1+log log(3T_A))/r). The cylinder estimate T_A≪_x A log(2A) and squarefreeness log A≤θ(r)≪r yield log log(3T_A)≪log(2r). This proves (2), with the shared endpoint counted just once.

For v≤T_A the true kernel has V_k(m)/V_k(A)≪_(x,k)1/v, T_A<T_m and p≤Q_A+T_A. The enlarged eligible parent sum equals S_k(X)+o(S_k(X)) at a finite positive derivative by second-moment-signed-height-dichotomy.md. As T_A tends to infinity the possible r tend uniformly to infinity, and bounded r allow only finitely many such parents and children. Charging (2) to every enlarged parent gives the stated horizon consequence. On the rare-parent U-tail, even the whole v≥1 congruence class is negligible relative to the selected high subtotal: apply (2) with K=1 and the already proved o(S_tail) bound for the U weight of supplying parents.

## Branching histories

In (1), a contributing B is itself genuinely supplying since 0<u≤q+O_C(1)≤T_B for large q, as x<1. In a divisibility chain of B in L≤log q<2L, the previous chain result (divisibility-chains-and-signed-successor-width.md, blob 13809c8df949ab2ac9695c093673057c656f19fe) gives O_x(L) members and log B_i≥iL−O_x(log L). Summing the complete (1) rows costs O_(x,k,C)((1+log L)/L), absolutely summable over dyadic L. Dilworth gives the corresponding width bound on the grandparents. The intermediate Br can be mutually incomparable even at one B.

For grandparents within Q_B^α multiplicative symmetric-difference distance of the nested prefixes of any prime set, α<1/2, their full determinant-region subtotal through X is O_(x,k,C,α)(1+log log log X). Indeed the two-variable packing proof of nested-prime-template-successor-rows.md (blob 672349c092dee84cf9a066b551c5a6c75b5032fa) still gives one B per cell. Charge at most a constant times the largest admissible terminal to it by (1). This is O(1/log B); for log B>3log X it is O_k(exp(−(log B)/3)) using m≥B, T_m≤X and the definition of V_k. Here P⁺(B)<r≪_C q and T_m≥q eventually, also when u<1. These give the support cap and horizon used in that harmonic cell sum.

For unrestricted B the determinant bound can be much larger than V_k(B) itself. Generic p not congruent to 1 modulo r with r⁻²≪v<1 and unrestricted grandparent families even inside (1) are not settled.
