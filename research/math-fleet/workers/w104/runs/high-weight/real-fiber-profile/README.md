# Exact reconstruction of real derivative fibers and a stronger exclusion sieve

This extends [the real-output mass identity](../even-slopes/REAL-OUTPUT-MASS.md), rather than replacing it. Let K=GF(Q), L=GF(Q²), Q=2^m, m≥2, and let f(x)=x^d be a power permutation (f(0)=0). Put s=d mod (Q−1). Write B_b for the number of x∈K with f(x)+f(x+1)=b. All counts below refer to increment one and outputs b∈K*. Scaling handles all nonzero increments.

## Exact per-output formula (arbitrary base and torus residues)

For the unordered relative-trace-one pairs {v,v+1}, use their norm N=v(v+1) as parameter. These are exactly the N∈K with absolute trace 1: v²+v=N has its two roots in L\K. Define g_N=f(v)+f(v+1) and A_N=f(v)+g_N v. Both lie in K, since relative conjugation swaps v and v+1. Both are independent of which root is chosen. The permutation assumption gives g_N≠0.

The inputs with relative trace 0 contribute B_b; those with relative trace 1 contribute 2 n_b where n_b=# {N : g_N=b}. For any remaining input x set T=Tr(x)∈K\{0,1}, w=1/T, v=wx and v'=w(x+1)=v+w. Both v and v' have trace one and their norms N,N' obey N+N'=w²+w. They are distinct because w≠0,1. The derivative is

    f(x)+f(x+1) = w^(−s) [A_N+A_N'+(g_N+g_N')v+w g_N'].

Since v has trace one, this output belongs to K exactly when g_N=g_N'. Thus for each unordered norm collision {N,N'} with common value g, put p=N+N', c=A_N+A_N'. The two roots w,w+1 of X²+X=p lie in K and are outside {0,1}: p is nonzero and has absolute trace zero. For either root, using the two choices of v for the first norm produces two x, and using the two roots at the other norm gives their translations x+1. These are four distinct inputs: the two norms distinguish the orientations and the two v distinguish the conjugates. They all have the same output

    b_w = w^(−s)(c+w g).

The other root gives four other inputs because it gives a different input trace. Conversely each remaining input of real output uniquely determines its unordered norm pair and its w; there is no overlap between collision/root indices. If the two outputs coincide they contribute eight, not four. Hence the exact histogram is

    M_b = B_b + 2 n_b + 4 #{({N,N'},w) : N≠N', g_N=g_N',
                               w²+w=N+N', b_w=b}.

This is both necessary and sufficient for the *real* fibers to be bounded by four. It does not bound the non-real fibers. Summing recovers the older identity 2Q+8C, where C=Σ_b binom(n_b,2).

## A stricter counting exclusion

Suppose all real fibers have size at most four. Then n_b≤2 for every b, so C equals the number of double bins of g. These C outputs cannot occur in the base derivative image B={b:B_b>0}; a double bin already contributes four. Each of the 2C collision/root indices also contributes four, so all their outputs must be distinct and avoid B and *all* of the image of g, in particular those C double bins. There are therefore 3C distinct outputs outside B, none zero. This proves the necessary inequality

    3C ≤ Q−1−|B|.

In fact, if U is the number of singleton g-bins outside B, then 3C+U≤Q−1−|B|. No estimate of the distribution of g is assumed. For inverse base (s=−1), the base derivative outside x=0,1 equals 1/(x²+x), so its image is the reciprocal of the nonzero absolute-trace-zero elements, together with output 1. When m is even 1 is already in that reciprocal set and |B|=Q/2−1; when m is odd it is not and |B|=Q/2. Consequently

    even m:  C≤floor(Q/6);
    odd m:   C≤floor((Q/2−1)/3).

These bounds improve the old sufficient exclusion C≥Q/4 in general. The exact histogram can eliminate many cases even when both counting tests fail.

For inverse base one can also simplify b_w=w(c+w g)=w(c+g)+p g. The two outputs coincide iff c=g, which immediately excludes the exponent. Their product is p(c²+c g+p g²); in the unit case this is nonzero. The two cross outputs must additionally satisfy absolute trace of 1/b equal to one and must not equal one, since neither is allowed in the base derivative image. These are additional algebraic constraints on every colliding norm pair.

## Reproducible finite census

Run `node replay.js` to generate the full JSON. It constructs GF(Q) via binary polynomial arithmetic and verifies the inverse of every nonzero element; it chooses a trace-one eta and uses omega²+omega=eta. It iterates exponents d=a(Q−1)−1 modulo Q²−1 (the actual torus residue is −(2a+1)); this enumerates each unit torus residue once, using relative conjugation to interpret the signs. It incrementally computes f(v), groups by g and builds the exact real histogram by the formula above. For all unit residues in m≤6, plus selected slopes in m=7,8, the implementation independently enumerates every x in L and compares each real histogram entry using original monomial powers. The total mass is checked independently in every case. No non-real exclusion is inferred from a surviving histogram.

| m | Unit residues | Old mass excludes | Strong count excludes | Exact real profile excludes | Direct full-field histogram checks |
|---:|---:|---:|---:|---:|---:|
|2|4|2|2|2|4|
|3|6|0|0|0|6|
|4|16|10|10|14|16|
|5|20|0|0|2|20|
|6|48|8|18|42|48|
|7|84|8|12|66|2|
|8|256|34|70|254|4|
|9|324|2|46|302|0|
|10|800|24|150|790|0|

The exact profile leaves only the two inverse torus signs at m=4 and 8. At m=6,8,10 slope nine is excluded by a real fiber; m=4 is also excluded, as follows from its congruence to the negative dyadic slope eight modulo 17. By subfield inheritance these finite cases cover slope nine at all half-degrees that are odd multiples of 4,6,8,10; this is not an all-even-degree result. The replay supports arbitrary unit torus residues at these tested half-degrees, including slopes not covered by the previous fixed-slope theorems. This is ordinary mathematical proof and arithmetic replay, not an official Lean receipt or the full H4 theorem.

The reduction R1 was not yet found on upstream main when this packet was prepared; existing held children remain untouched. No upstream claim or duplicate PR is made.
