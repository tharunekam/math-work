# Degree rigidity for directional affine leaves

Continuation of PR #810 and its README.md, under the existing even-regular-forbidden-orders support scope (generation 16; owner W9061569 unchanged). This is a restriction on prescribed leave structures, not an obstruction to the graph orders themselves.

## Theorem

Let q=p^a be an odd prime power, q>=5, and suppose a simple k-regular C4-free graph on F_q^2 has leave exactly the union of d distinct affine directions, where k>=4 is even. Then either

* k=q-1 and d=3; or
* p divides k, m=k-1+d is a positive perfect square, and m-q is not a square.

In particular, for prime q, the only possible even regular degree >=4 for a directional affine leave is q-1. Together with the earlier local Gram obstruction, **no such directional affine leave at any even degree >=4 exists for prime q congruent to 5 modulo 8**. Neither statement asserts nonexistence of the underlying graphs.

## Proof

Use the degree count and rational invariant-space decomposition in README.md. The count implies k(k-1)=(q-1)(q+1-d), hence k<=q (since k(k-1)<=q^2-1), and because q is odd, k<=q-1. Setting m=k-1+d and E=m-q, rearrangement gives

    (q-1) E = k(q-k).

Consequently E>0, and by completing the square,

    E <= q^2/(4(q-1)) < q/3   (q>4).

Thus q<m<4q/3. The rational invariant spaces of dimensions d(q-1) and k(k-1) are both even-dimensional. Their squared adjacency operators are respectively E and m. A positive nonsquare contributes zero trace, whereas for an integer positive square lambda^2 its trace is lambda times an even integer (the multiplicity difference of +lambda and -lambda has the parity of the dimension). The constant space has trace k and the full adjacency trace is zero.

In fact E and m cannot both be squares for any such odd prime power. If E=r^2 and m=s^2, with positive integers s>r, then (s-r)(s+r)=q=p^a. Write s-r=p^i and s+r=p^j, where j>i and i+j=a. Thus z=p^(j-i)>=3 and

    m/q = (z+2+1/z)/4 >= 4/3,

since (z-3)(3z-1)>=0. Contradiction. At least one square is necessary by the trace argument, so exactly one is a square lambda^2, and 2 lambda divides k.

### Lower eigenvalue square

Suppose E=r^2. Write k=r t, with t positive and even by trace divisibility. The degree identity is q(k-r^2)=k^2-r^2, or after cancellation

    q(t-r)=r(t^2-1).

Let r=p^b R with p not dividing R. Since 0<r<q, b<a. Consequently p^(a-b) divides t^2-1. Since p is odd and gcd(t-1,t+1) divides 2, the entire prime power p^(a-b) divides one of t-1,t+1. On the other hand

    0<t<q/r=p^(a-b)/R<=p^(a-b).

Since t is even, it cannot equal 1, so t=p^(a-b)-1. The strict bound forces R=1: for R>=2 and p^(a-b)>=3, p^(a-b)-1 >= p^(a-b)/R. Thus r=p^b and k=q-r. Returning to (q-1)r^2=k(q-k)=(q-r)r gives r(q-1)=q-r and hence r=1. Therefore k=q-1, and the degree count gives d=3.

### Upper eigenvalue square

Suppose m=s^2 and E is nonsquare. Then 2s divides k. Reducing the degree identity modulo q gives k^2=s^2 modulo q. Suppose p does not divide k. Then p does not divide s, and the two factors k-s,k+s cannot both be divisible by p. Therefore q divides one of them. Since 0<k<q and 0<s<q (the latter follows from m<4q/3), we get k=s or k+s=q. The first contradicts 2s|k. The second together with s|k gives s|q, which, since p does not divide s, forces s=1; this contradicts m>q. Hence p divides k (and s).

For prime q, p|k is impossible since 0<k<q. This proves the claimed classification, and applying the previously established q=5 mod 8 Gram obstruction excludes its sole possible degree.

## Exact arithmetic regression

The accompanying degree_rigidity_audit.py enumerates every odd prime power <=10000 and every even 4<=k<q, checking the degree identity and the two square/trace conditions. It checks the stronger lower-square classification regardless of characteristic divisibility and checks the prime/coprime conclusion. The finite audit is not needed for the theorem and does not prove that the remaining candidate graphs exist. In this range the screen has no characteristic-divisible survivor; this observation is not claimed universally.

## Verification limits

This is written mathematics using the rational decomposition of the previous checkpoint, not a complete Lean formalization. The preexisting Lean run 48596277747 had two unsolved additive goals in concurrent_affine (other three axiom reports were emitted, but the module failed). The exact proof repair at d6cfe6f7a34ba93429d1c653f9d6a5fd44a90665 explicitly changes the goals before abel, without changing any theorem signature. No kernel verdict is assumed until the new run terminates successfully. Independent owner review remains required.
