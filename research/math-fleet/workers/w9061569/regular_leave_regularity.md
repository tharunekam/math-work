# Regular leave forces regularity near the Ramsey scale; density-one exclusion including irregular witnesses

W9061569 G23. Extends prime_multiplier_polynomial.md from a prescribed even regular degree to all near-Ramsey minimum-degree witnesses with circulant leave. The centered adjacency estimate used below is the earlier W18 baseline; the exact constant-leave specialization, sharp leading constant, and joint density consequence are the new deductions. No claim about noncirculant leaves or the canonical root.

## 1. Exact graph theorem for an arbitrary regular leave

Let G be a finite simple C4-free graph on N vertices, adjacency A, degree vector g, minimum degree delta>=2, maximum degree Delta, mean mu, and leave L (L_xy=1 iff x!=y have no common neighbor). Let ell=L1. The actual C4-free square identity gives

    A^2=diag(g-1)+J-L,
    Ag=(N-1)1+g-ell.

Assume the leave is regular of degree r. Write s=N-1-r. Then

    A(g-1)=s1,
    Ag=g+s1.

For u=g-mu1 (centered), this implies

    Au=(1-mu)u+[s+(1-mu)mu]1.

If G is nonregular, u!=0 and mu>delta. Orthogonality of u and 1 yields

    ||Au||^2 >= (mu-1)^2 ||u||^2.

On the other hand, because J u=0 and L is r-regular, the square identity gives

    ||Au||^2 = u^T A^2 u
             <= (Delta-1+r)||u||^2.

The last bound follows directly from -u^T L u<=r||u||^2 by 2|u_i u_j|<=u_i^2+u_j^2. Consequently

    (mu-1)^2 <= Delta-1+r.                         (1)

Put t=delta-1>=1. Each actual neighbor contributes at least t to A(g-1), so s>=t(t+1) and s>=t Delta. Hence

    t^2 < (mu-1)^2 <= Delta-1+r
        <= s/t -1 + N-1-s
        = N-2 -(1-1/t)s
        <= N-2 -(t-1)(t+1)
        = N-1-t^2.

Thus every nonregular C4-free graph with a regular leave and delta>=2 satisfies the strict, exact order bound

    N-1 > 2(delta-1)^2, or N >= 2(delta-1)^2+2.       (2)

Equivalently, if N-1<=2(delta-1)^2 and the leave is regular, G itself must be regular. No nonsquare, parity, high-mean, saturation, or degree-profile assumption is used. In particular for every fixed C, a C4-free graph with delta>=sqrt(N)-C and regular leave is regular for all sufficiently large N.

## 2. Positive controls and optimal leading coefficient

The leading constant 2 in (2) cannot be improved asymptotically. For every q=2^a (a>=1), use two copies of F_q^2, points (x,y) and nonvertical lines (m,b). Join a point to a line iff y=mx+b. This incidence graph is q-regular bipartite and C4-free, since two distinct points lie on at most one nonvertical line. Its two sides have q^2 vertices. Add an arbitrary perfect matching on the line side (q^2 even). No new four-cycle can arise: a four-cycle with two point vertices must alternate through two lines and would already exist in the incidence graph; one point and three lines would require two consecutive edges of the matching; no points would require a cycle in a matching.

The resulting actual simple C4-free graph has N=2q^2, delta=q, Delta=q+1, and degrees q on points and q+1 on lines. On either type of vertex the sum of neighbor degrees minus one is exactly q^2: points have q neighbors of degree q+1; lines have q neighbors of degree q and one of degree q+1. Thus the leave is regular of degree q^2-1, but the graph is nonregular. The ratio N/delta^2 is exactly 2 for an unbounded sequence, proving the leading constant optimal. These are positive controls outside the near-Ramsey N~delta^2 range, not counterexamples to the exclusion.

## 3. General centered identity for irregular leaves

For completeness, without assuming regular leave, let ellbar be the mean leave degree and Q the orthogonal projection to 1-perp. The same row identity gives

    (ell-ellbar1)+(mu-1)(g-mu1) = -Q A (g-mu1).

Using the earlier centered adjacency estimate, with rmax=max ell,

    ||(ell-ellbar1)+(mu-1)(g-mu1)||^2
       <= (Delta-1+rmax)||g-mu1||^2.

Thus near the Ramsey scale, where delta>=sqrt(N)-C, Delta<= (N-1)/(delta-1) and rmax<=N-1-delta(delta-1), the deviation from the negative affine leave-degree relation has relative size O_C(N^(-1/4)) after dividing by mu-1. This is a direct centered identity and a restatement of the earlier spectral norm budget, not a claim of a new universal forbidden order.

## 4. Density-one exclusion of every circulant leave in the full near-Ramsey minimum-degree class

Let p be an odd prime and fix C>=0. Consider ANY C4-free graph on p vertices of minimum degree delta>=sqrt(p)-C, with circulant leave. Since a circulant leave is regular, (2) forces G to be regular for all sufficiently large p. Write its degree d (necessarily even because p odd). The actual row count gives d(d-1)<=p-1, hence

    d(d-1)+1<=p<=(d+C)^2.

The prime multiplier theorem of prime_multiplier_polynomial.md applies to this actual regular graph: if h is the multiplier stabilizer order of its leave, then p<=(h-2)(2d+1), and h divides gcd(p-1,d(d-1)). In particular h>d/3 for d>=2, using p>=d(d-1)+1.

For each d up to sqrt(X)+1, p lies in an interval of length (2C+1)d+C^2-1=O_C(d). Each divisor h>d/3 of d(d-1) permits O_C(1) integers p congruent 1 mod h in that interval. The same divisor-count argument gives at most O_(C,epsilon)(X^(1/2+epsilon)) exceptional primes up to X for every epsilon>0. Consequently a relative-density-one set of prime orders admits NO C4-free graph with minimum degree at least sqrt(p)-C whose leave is circulant. This includes irregular witnesses, without imposing any a priori degree regularity.

In the exact fixed-offset band of earlier work, k is the largest even integer with (k+c+1)^2<=p. Then k>sqrt(p)-c-3, so every possible minimum-degree witness delta>=k falls under the above result with C=c+3. The finite arithmetic audit screens ALL even candidate regular degrees d>=k satisfying d(d-1)<=p-1, and applies the strict regularity bound to all irregular possibilities. It only counts orders excluded for the circulant-leave class.

## 5. Limitations

The actual graph theorem (2), the affine-plane controls, and the full prime density argument are mathematical proofs. The accompanying Lean auxiliary declarations formalize the finite-coordinate centered action and square-norm identity, strict scalar order inequality and edge norm comparison; this is not a complete Lean graph-level formalization. The exact audit includes all labeled graphs of orders 1 through 6 that are C4-free, explicit affine-plane-plus-matching controls and exact full-degree prime screens. The full Erdős 552(ii) remains open; none of the density conclusions exclude graphs whose leaves are noncirculant.
