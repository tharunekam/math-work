# Mesoscopic obstruction to a nested cover by cubic algebraic clouds

Written restricted theorem, not an answer to Erdos 41. This is independent of the modular maximality result in BoseSaturation.md and does not require the ambient integer set to satisfy B3.

## Statement

For an arbitrary prime power q let M=q^3-1, choose theta generating F_(q^3) over F_q and a primitive element g, and put B={log_g(theta+a):a in F_q} in Z/MZ. A cloud means the set of residues uB+v modulo M, for arbitrary integers u,v (u need not be a unit). Its integer lift is the complete inverse image under reduction modulo M.

For any interval I of consecutive integers of diameter H, where 1<=H<=M/8, its intersection with a lifted cloud contains at most

    32 q H/M + 8 sqrt(q) + 1

distinct integers.

In particular, suppose an integer set A has |A cap [0,X]| >= c X^(1/3) for every sufficiently large integer X. Fix constants alpha,beta>0. If A cap [0,N] is covered by r(N) lifted clouds with moduli in [alpha N,beta N], then

    r(N) >= C(c,alpha,beta) N^(1/9)

for all sufficiently large N for which such a cover exists. The result holds even when each covering cloud is chosen independently at each N. In particular it rules out a critical lower density in a nested construction whose prefixes are contained in a bounded number of affine Bose-Chowla cubic clouds at comparable scales.

## Proof of interval estimate

Use the classical Katz character-sum theorem (An Estimate for Character Sums, 1989, Theorem 1): for every nontrivial multiplicative character chi of F_(q^3)^*, and theta of degree three over F_q,

    |sum_{a in F_q} chi(theta+a)| <= 2 sqrt(q).

Equivalently for all k not divisible by M,

    |sum_{b in B} exp(2 pi i k b/M)| <= 2 sqrt(q).

Let h=gcd(u,M), with gcd(0,M)=M. All cloud residues are in one residue class modulo h. If h>H, any lifted cloud has at most one element in the interval, establishing the estimate immediately.

Otherwise h<=H. Choose K=floor(M/(4H)), so K>=M/(8H) and K<=M/(4h). For j=1,...,K-1, ju is not zero modulo M because the period is M/h. Let x0 denote the left endpoint of I and write

    F_K(y) = (1/K) |sum_{j=0}^{K-1} exp(2 pi i j y/M)|^2
           = sum_{|j|<K} (1-|j|/K) exp(2 pi i j y/M).

If y lies in [0,H], the phases lie in an arc of length <=pi/2. Rotation to the middle of that arc makes every real part >=1/sqrt(2), giving F_K(y)>=K/2 (the weaker K/4 suffices). Since F_K is nonnegative and H<M, every distinct lifted cloud element in I corresponds to at least one b in B, and each b contributes to at most one such integer. Hence

    (K/4) |I cap lift(uB+v)|
       <= sum_{b in B} F_K(ub+v-x0)
       <= q + 2 sqrt(q) (K-1).

The last inequality is the character bound and the identity sum_{0<|j|<K} (1-|j|/K)=K-1. Divide by K/4 and use K>=M/(8H). This proves the estimate, including nonunit multipliers, without invoking equidistribution of an integer lift.

## Proof of the cover obstruction

Take H=floor(N^(5/6)). For every sufficiently large N and every permitted modulus, H<=M/8, and q=(M+1)^(1/3) is comparable to N^(1/3), with constants depending only on alpha,beta. Thus qH/M=O(N^(1/6)) and sqrt(q)=O(N^(1/6)). The interval bound gives O(N^(1/6)) points of each cloud in [0,H]. But the lower counting hypothesis demands at least c H^(1/3), of order N^(5/18). The covering condition includes this interval, so

    c H^(1/3) <= |A cap [0,H]| <= O(r(N) N^(1/6)),

and r(N)>=Omega(N^(5/18-1/6))=Omega(N^(1/9)).

A version allowing outliers is immediate: if r(N)=o(N^(1/9)), the union of the r clouds covers only o(N^(5/18)) of the points in [0,H]. Therefore at least (c-o(1)) H^(1/3) points must be outside the cloud cover in this initial mesoscopic interval. This does not rule out an o(N^(1/3)) exceptional set on the whole prefix: all these outliers may lie in the early interval.

The choice of H balances the uniform main term qH/M against the character error sqrt(q); neither an unproved sharp short-interval estimate nor a zero-carry assertion is needed.

## Scope and source

* N. M. Katz, An Estimate for Character Sums (1989), Theorem 1 (degree-three specialization of the d-1 bound). This deep input is not formalized here.
* The exact support and robust deletion theorem in BoseSaturation.md concerns fixed modular B3 maximality; it does not yield this interval obstruction, and neither theorem assumes that arbitrary dense B3 sets have algebraic structure.
* The official desk's existing typical-scale concentration and packed-counts positive-limsup construction are not the asserted cloud-cover result. The distinction is an explicit necessary polynomial number of independently chosen, comparable-modulus algebraic clouds even with arbitrary affine multipliers and with no modular B3 condition on their union. The earlier positive-limsup construction is compatible with this lower-density obstruction.
* The finite cubic-deadline question remains open. No argument has been supplied that every hypothetical critical-density B3 sequence is covered by o(N^(1/9)) such clouds, and there is no assertion that it is.

