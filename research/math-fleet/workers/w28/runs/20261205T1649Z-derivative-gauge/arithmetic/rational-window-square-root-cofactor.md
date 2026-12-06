# A square-root lower bound for the cofactor in rational Euler windows

Fix C>0 and a reduced rational x=a/b in (0,1) which is not φ(k)/k for any squarefree k. In particular the theorem applies to 3/4 and 5/8: the reduced denominator of any squarefree Euler ratio is squarefree. For each prime p≤H select p independently with probability 1/p. Write m for their product and c/d=φ(m)/m in lowest terms. On the event W={|c/d−x|≤C/H}, for large H let q=P⁺(m)=P⁺(d), t=d/q, and h=gcd(c,q−1).

* For every ε,σ>0, there is η>0 such that H Pr(W, q≥H^(2/3+σ), h≤q^(1/2−ε)) ≪ H^(−η).
* For every ε>0 there is η>0 such that H Pr(W, t≤q^(1/2−ε)) ≪ H^(−η).
* For every θ<1/3 there is η>0 such that H Pr(W, t≤H^θ) ≪ H^(−η).

All estimates concern the actual unrestricted finite prefix. No upper bound on m or t is imposed in the first assertion. The proof is independent of the previous peeling or short-interval-prime estimates.

## A weighted divisor count

Write R_n=φ(n)/n. Set n_H=ceil(3 log H/log log H). With probability 1−H^(−3+o(1)), ω(m)≤n_H. Indeed, if λ=∑_{p≤H}1/p, then λ≤e log ζ(1+1/log H)≤e log(1+log H) by the Euler product and the integral bound on the zeta function. The independent bits give Pr(ω(m)≥n_H)≤λ^n_H/n_H!≤(eλ/n_H)^n_H. On the remaining event every divisor z of m has τ(z)≤2^n_H=H^o(1) and log z≤n_H log H. The constants are uniform over z.

Fix D>0. In a prime-size dyad Q≤q<2Q with Q≥H^c for any fixed c>0, let Z consist of squarefree z≤H^n_H for which ω(z)≤n_H and |R_z−x|≤D/Q. For every fixed 0<δ<c/4,

    ∑_{z∈Z} 1/z ≪ Q^(−1/2) H^(δ+o(1)).                         (1)

Take L=Q^(1/2)H^(−δ), and Δ=max(1,2b n_H). Nonattainment implies |R_z−x|≥1/(bz), so every admissible z exceeds L for large H. Write its prime factors in increasing order. At each partial product u<L with next prime p, |R_u−x|≥1/(bu) by the same nonattainment. Also R_u−R_z≤n_H/p. Since D/Q≤1/(2bu), this gives p≤2b n_H u≤Δu.

For each prefix up to and including its first crossing of L, we claim that every y in [1,u] has a divisor e|u in [y/Δ,y]. For u=1 this is immediate. When adjoining p≤Δu, keep an old divisor if y≤u. For u<y<p use u itself. For y>u and y≥p use p times an old divisor for y/p, since 1≤y/p≤u. The cases include equality at p or u. The claim on the crossing prefix gives a divisor e|z with L/Δ≤e≤L.

Put f=z/e. On actual candidates f is squarefree and R_f≥1/(ω(f)+1)≥1/(n_H+1), by bounding the ith distinct prime below by i+1. For fixed f, multiplicativity gives |R_f R_e−x|≤D/Q, so R_e lies in an interval of length at most 2D(n_H+1)/Q<1/L². Different reduced rationals of denominator ≤L differ by at least 1/L². Equality R_e=R_e' for squarefree indices forces e=e': cancel common primes, after which the largest prime in the union cannot divide any numerator from either side and survives in the denominator on exactly one side. Therefore each f contributes at most one such e. Counting a z more than once can only increase the upper bound. Finally

    ∑_{z∈Z}1/z ≤ (Δ/L) ∑_{f≤H^n_H}1/f
                   ≪ Q^(−1/2) H^δ (1+n_H)(1+n_H log H),

which proves (1). The interval defining Z may extend to either side of x.

## Deleting the largest marked prime

For large H the window excludes m=1 and R_m≥x/2. The largest prime q of m survives in d because it divides none of the factors p−1 for p|m. Let z=m/q. Removing q multiplies the ratio by q/(q−1), so |R_z−x|≤D/Q on our dyad for a constant D depending only on x,C. Moreover

    v=(q−1)/h divides z,          q=1+hv.

Indeed R_z=c/[t(q−1)]. As gcd(c,t)=1, the reduced denominator of R_z is exactly tv. It divides the squarefree index z, and hence v|z. The exact prefix weight of m equals ∏_{p≤H}(1−1/p)/φ(m)≤2/(xm)=2/(xqz) in the window.

For fixed z,v, any candidate q∈[Q,2Q] is 1 modulo v. The preimage of [x−C/H,x+C/H] under u↦R_z(1−1/u), restricted to [Q,2Q], has length at most O_{x,C}(Q²/H), since its derivative is R_z/u²≥x/(8Q²) whenever there is a candidate. Thus it contains O(1+Q²/(Hv)) possible q. Under h≤q^(1/2−ε), v≫Q^(1/2+ε). We may restrict to 0<ε<1/2 by monotonicity. Each z has at most τ(z)=H^o(1) choices of v. Dropping primality and other constraints enlarges this count. Equations (1) and the individual weight give the normalized dyadic estimate

    H Pr(W, Q≤q<2Q, h≤q^(1/2−ε), ω(m)≤n_H)
        ≪ H^(δ+o(1)) (H Q^(−3/2) + Q^(−ε)).                    (2)

On q≥H^(2/3+σ) choose c<2/3+σ, and choose δ positive smaller than c/4, σ/2 and cε/2. The first term in parentheses saves 3σ/2 apart from fixed dyadic constants and the second saves cε. The O(log H) dyads and the discarded rank tail preserve a fixed power saving. This proves the first assertion.

For the others, set k=bc−ad≠0. Then 1≤|k|≤bC tq/H, hence qt≫H. Also h|bc−at(q−1)=at+k, which is nonzero: equality would give R_z=x. Because q≤H and |k|≤bC t, it follows that h≤(a+bC)t. If t≤q^(1/2−ε), then q≫H^(1/(3/2−ε)), giving the strict 2/3 margin, and h≤q^(1/2−ε/2) for large H. The first assertion proves the second. If t≤H^θ with θ<1/3, then q≫H^(1−θ) and θ/(1−θ)<1/2, so the second proves the third.

## Consequence for a distinguished mark

Any selected prime p≥H^u implies q≥H^u. For u>2/3 and any fixed ε>0, uniformly apart from normalized mass O(H^(−η)), the above window with such a mark satisfies h>q^(1/2−ε) and t≫q^(1/2−ε). In particular d≫H^(3u/2−ε). On a signed shell c₀/H≤|c/d−x|≤C/H for fixed c₀>0 the reduced error |bc−ad| is then ≫H^(3u/2−1−ε). At u=30/43 the limiting error exponent provided by this inequality is 2/43. As fixed u increases to 1 it tends to 1/2. The endpoints of the square-root and absolute one-third exclusions, and the full-law derivative at x, remain open.
