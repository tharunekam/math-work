# Independent audit of the short-cofactor exponent 2/7

For fixed unattained a/b in (0,1) and fixed C, the ordinary independent Euler prefix through H gives a power saving in H times the probability of |φ(m)/m−a/b|≤C/H and d/P⁺(d)≤H^θ for every fixed θ<2/7. Here d is the reduced denominator. The proof concerns the stated finite-prefix sector. The bounds also imply the corresponding necessary restriction at a positive derivative via the earlier prefix-transfer lemma.

I checked the dyadic estimate, exact arithmetic, divisor counting and limiting inequalities independently. The bounds below include the divisibility conditions relevant to making the estimate uniform. The input definitions and two-layer cylinder bound are those of the W28 exact-peeling manuscript in commit 02a71e0.

Let t=d/q∼S, k=bc−atq with |k|∼K≥1, q−1∼X, λ=XS/(HK)≫1, A=at, y=A+k≠0, h=gcd(c,q−1), v=(q−1)/h∼W=X/h, Y=y/h, j=gcd(c/h,φ(t)), D=φ(t)/j, c₁=c/(hj). The first residual denominator Dv divides m/d. It follows that D,v are squarefree, gcd(D,v)=1 and gcd(t,v)=1. In particular N=tv is squarefree and φ(N)=φ(t)φ(v). For the actual G=gcd(c₁,φ(v)), put U=φ(v)/G and V=c₁/G. Then

    b j V φ(v)=U(Av+Y),       bVφ(N)=DU(aN+Y).

Moreover V≪DU(log log H)², since V=(U/b)(A/j+Y/(jv))v/φ(v) and t/φ(t)≪log log H.

The quarter-power middle-divisor bound applies on G∼W/B (allow B bounded below by a positive constant). Its two normalized contributions in dyads of the indicated sizes, up to H^ε, are

    E₁=H^(-1/2) S² K^(-1/2) λ^(-3/2) (h/S)^(1/2) (j/S),
    E₂=H^(-1/4) S^(1/2) K^(-1/4) λ^(-5/4) (h/S)^(1/4).

The expression E₂ has a fixed power saving for θ<2/7. The additional bound O(H^ε/(Bλ)) comes from bj dividing Av+Y: solvability implies gcd(A,bj) divides gcd(A,Y)≤ab, so the interval has O(W/j+1)=O(W/j) choices. Here W≫H/S²≫j uniformly because θ<1/3. Multiply the label weight H h²jG/(S²X³ log H) by O(SK H^ε) choices of t,k,h,j. Variables h,j in formulas denote their dyadic sizes.

A failure of a power saving admits dyads along a sequence with convergent base-H logarithmic exponents, and with each available upper bound at least H^(-o(1)). Divisor factors are H^o(1), and there are at most a power of log H many dyads. Write s=log_H S, κ=log_H K, ρ=log_H(S/h), μ=log_H(S/j) for limiting exponents. They are nonnegative, with inequalities insensitive to constant factors. The coarse bound makes B,λ=H^o(1), and E₁ forces

    (κ+ρ)/2+μ≤2s−1/2,       1/4≤s≤θ.

Consequently U≤H^o(1), D≤H^(μ+o(1)), |Y|≤H^(ρ+o(1)) and N∼M=H^(1−s+κ+ρ+o(1)). In particular DU|Y|≪√M with a power margin. Indeed μ+ρ≤4s−1 and 4s−1<(1−s)/2 throughout s≤2/7.

For any prime prefix e of N followed by prime p, the multiplicative drop of R_e=φ(e)/e satisfies 0≤R_e−R_N≤(log H)/p up to an absolute constant. If bV R_e≠aDU, its distance to aDU is at least 1/e, but is at most O(bV log H/p)+DU|Y|/N. For e≤N/(2DU|Y|) this gives p≪bV e log H. For greater e, one has p≤N/e<2DU|Y|≤e for sufficiently large H. Equality bV R_e=aDU would give Y<0 and p≥aN/|Y|. Since N≫Y² at these exponents, only p could then remain. Substitution gives |Y|=aN/p. Also p≫t because N/|Y|≫X≫t, whence p|v and N/p≥t, contrary to |Y|=o(t) (ρ≤4s−1<s). This covers the possible first prefix e=1 too.

Thus p≤Δe for every next prime, with Δ=H^(μ+o(1)). If all divisors of a partial product L approximate every real z∈[1,L] from below within a factor Δ, adjoining a prime p≤ΔL preserves this property on [1,pL]: retain old divisors for z≤L, use L for L<z<p and multiply a divisor approximating z/p by p for z≥p. Induction starting with 1 supplies a divisor e of N in [√M/(O(Δ)),O(√M)].

For any such e write N=e l. The condition φ(e)|DU(ae l+Y) implies that admissible l lie in one arithmetic progression, giving at most 1+O(M gcd(DU,φ(e)) gcd(e,Y) log log H/e²) choices. This uses gcd(ae,Y)≤a gcd(e,Y); the coefficient a here is the fixed numerator of the centre, not at. Sum first over D≤Dmax and U≤Umax. The inequality gcd(DU,m)≤gcd(D,m)gcd(U,m) and the divisor expansion give total at most Dmax Umax τ(m)². For fixed Y, summing e uses Σ_{e≥z} gcd(e,Y)/e²≪τ(|Y|)/z, uniform for nonzero Y. This yields O(H^ε √M Δ Dmax Umax) for pairs of N and the parameters D,U.

Each N has H^o(1) possible divisors t, and for fixed Y,t the relation |hY−at|≪K gives O(1+K/|Y|) possibilities for h and k together. Summing a dyad of nonzero |Y|≤H^(ρ+o(1)) gives H^(max(ρ,κ)+o(1)). All remaining values are determined, since v=N/t and q=hv+1. Thus the total count is

    ≤ H^((1−s+κ+ρ)/2 + 2μ + max(ρ,κ) + o(1)).

The per-label normalized weight is at most H^(−1+2s−2κ−ρ−μ+o(1)). Combining exponents and using max(ρ,κ)≤ρ+κ gives

    −1/2+3s/2−3κ/2−ρ/2+μ+max(ρ,κ)
    ≤ −1/2+3s/2−κ/2+ρ/2+μ
    ≤ −1+7s/2−κ<0.

This contradicts the selected dyads. Compactness gives a fixed saving exponent depending on θ. The endpoint θ=2/7 and the mass of larger cofactors remain undecided.
