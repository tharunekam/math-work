# Growing-anchor trace collisions at the conference boundary

Independent W16 graph-support scope, building on BoundaryTriangleProfileStability.md and the signed-degree identity in the primary W16 ConferenceSaturation.lean. This is a written finite graph theorem with an exact reproducible integer replay, not a stock proof of Erdős 77. The primary W16 graph/shattering work remains with its owner. The new contribution supplies a source of large trace families under a quantitative near-conference hypothesis, without assuming that anchors form monochromatic cliques.

## 1. Agreement bounds for distinct vertices

In a two-colouring of K_n, n >= 3, write a(w,z)=+1 for red and -1 for blue, with zero diagonal. Let c(w,z) count the exterior common neighbours in the colour of wz. Suppose c(w,z)<=T for every distinct pair. Put

    s=4T+5-n, q_w=sum_z a(w,z), Q=sum_w q_w^2,
    delta(w,z)=T-c(w,z).

The already established Goodman identity is 8 sum_{w<z} delta(w,z)+3Q=n(n-1)s, so s>=0 and Q<=n(n-1)s/3.

Let H(w,z) be the number of exterior vertices v for which a(w,v)=a(z,v). Expanding 4c(w,z) as the sum over v outside {w,z} of
(1+a(w,z)a(w,v))(1+a(w,z)a(z,v)), and using the signed degree sums, gives

    2H(w,z)-(n-2)=s-1-4delta(w,z)-a(w,z)(q_w+q_z).       (1)

For a real threshold h>=0 let G={w: |q_w|<=h}, g=|G|. Define d=n-2 and B=max(0,s+2h-1). For distinct w,z in G, (1) gives

    2H(w,z)<=d+B.                                      (2)

If h>0, n-g<=Q/h^2. The case s=0 forces Q=0, so h=0 gives G=V and H(w,z)=(n-3)/2 for every distinct pair.

## 2. Exact all-anchor collision identity

Choose a uniform k-element anchor set S, 0<=k<=n-2; L=2^k. For each subset A of S, x_A(S) counts those w in G outside S whose red neighbourhood in S is exactly A. Put m_S=g-|G intersect S| and

    V(S)=L sum_A x_A(S)^2-m_S^2
        =L sum_A (x_A(S)-m_S/L)^2 >=0.

The following identity is exact, including repeated ordered exterior pairs:

    binom(n,k) E[V(S)] =
       (L-1) g binom(n-1,k)
       + sum_{w,z in G, w!=z}
           [L binom(H(w,z),k)-binom(n-2,k)].           (3)

Indeed, the sum of x_A^2 counts ordered pairs in G outside S with identical trace on S. A diagonal pair contributes once for each S avoiding that vertex; a distinct pair contributes once for each S contained in its H agreement coordinates (which exclude both vertices). The sum of m_S^2 has the same diagonal term, and every distinct pair contributes binom(n-2,k). Subtract. This is independent of any sampling or asymptotic approximation.

For integers 0<=H<=d and k<=d,

    binom(H,k)/binom(d,k) <= (H/d)^k,

using the product of the k falling-factorial ratios when H>=k; otherwise the numerator vanishes. The k=0 ratio is one. From (2), L binom(H,k)<=binom(d,k)(1+B/d)^k. Substituting into (3) gives the exact upper bound

    E[V(S)] <= (L-1)g (n-k)/n
        + g(g-1) [(n-k)(n-k-1)/(n(n-1))]
                         [(1+B/d)^k-1].              (4)

This keeps the exact finite-population correction, rather than sampling coordinates with replacement.

## 3. Average total-variation stability for growing anchor sets

Let y_A(S) count the full exterior V minus S, including the bad vertices outside G. Set

    L1(S)=sum_A |y_A(S)-(n-k)/L|.

By Cauchy-Schwarz the analogous L1 error for G outside S is at most sqrt(V(S)). Restoring bad vertices changes this L1 error by at most 2(n-g), by the triangle inequality between their actual trace counts and their uniform comparison. Thus (4) and Cauchy-Schwarz on the uniform anchor choice imply

    E[L1(S)]/n <= sqrt((L-1)/n + ((1+B/d)^k-1))
                       + 2(n-g)/n.                   (5)

For a sequence with n->infinity, 2^k/n->0, and k^2 s/n->0, the right side tends to zero. For s>0 and k>=1 take h=n (s/(nk))^(1/3). Then (n-g)/n <= (k^2 s/n)^(1/3)/3 and kB/d <= (k s+2kh)/(n-2) ->0. Consequently (1+B/d)^k-1 ->0. For s=0 use h=0, so B=0; k=0 is trivial. Since k=o(n) under 2^k/n->0, this also yields average total variation L1(S)/(2(n-k))->0. By Markov, the proportion of anchor sets whose exterior trace distribution has total variation above any fixed positive threshold tends to zero.

In particular at exact conference saturation, almost every anchor set of size floor((1-epsilon) log_2 n), for any fixed 0<epsilon<1, has asymptotically uniform exterior traces in total variation. This is a growing-dimensional statement, not only a fixed-triangle cell identity.

## 4. Full exterior shattering at exact saturation

At s=0, g=n and B=0, so (4) strengthens to E[V(S)] <= (L-1)(n-k). Every absent trace contributes (n-k)^2/L to V(S), because its count is zero and the reference count is (n-k)/L. Hence the expected number of absent traces is at most

    L(L-1)/(n-k).                                    (6)

Whenever 2^k(2^k-1)<n-k, some k-element anchor set has all 2^k traces realized by exterior vertices. More generally (6) upper-bounds the probability of any absent trace. For k=floor((1/2-epsilon)log_2 n), almost every anchor set is exterior-shattered as n grows (0<epsilon<1/2). At k near log_2 n the total-variation conclusion alone does not imply that every trace occurs.

For an actual red-K_r / blue-K_r avoider at conference saturation, such a shattered set S with k>=R(t,t), 1<=t<r, contains a monochromatic t-clique. Fix the pattern on that clique to its own colour. The 2^(k-t) remaining patterns give distinct exterior witnesses in its same-colour common neighbourhood. Therefore

    2^(k-t) <= R(r-t,r)-1.

This is the W16 shattering-to-Ramsey implication with disjoint exterior witnesses supplied by (6), not a claim of a stronger asymptotic recurrence. The critical graph need not attain the conference bound, and near saturation in a sequence of actual critical graphs has not been established. Neither parent root obligation follows from this result.

## 5. Evidence and limitations

Run node check_trace_collisions.js. The exact replay checks all labelled graphs of orders 3 through 6 and Paley graphs of orders 5, 13, 17, with threshold set {0,1,n-1}. It checks (1), (2), (3), the integer-cleared version of (4), and all applicable shattering conclusions using actual exterior traces, without replacing the graph by an independent model. The larger Paley tests enumerate anchor sizes through four. Receipt trace_collision_test.json is the actual stdout of Node 22.16.0; source SHA256 ff3efbe01fdd3d62053d998ea9456f4575ba05d8235c3b04593314b4163e93af, stdout SHA256 adf8b064146a77ecd83fa80348f47c9a1ee003b717e0a931d6844ccf592ce3bc.

TraceCollision.lean isolates the weighted finite collision identity and the scalar good-row agreement bound. It is a fresh auxiliary draft, not verified until its exact pinned native gate completes. No stock root submission is justified. The active W16 primary and W840 RAMSEY repairs have not been edited.
