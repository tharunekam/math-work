# Seven positive ordinary movers are impossible

There is no one-sided factorial-moment identity with exactly seven positive ordinary velocities. All positive exceptional velocities, fixed marks, offset sizes and spacings are unrestricted. Consequently there is no one-sided identity with 6 through 12 positive exceptional velocities, for any ordinary moving count. These are results about unbounded families. Isolated numerical coincidences and higher moving counts remain possible under these arguments.

For a fixed set \(C\) of positive-exponent dyadic marks, write \(W_d(C)=\sum_q(d)_q e_q(C)\), with rising factorials. At a realization of a one-sided polynomial identity let \(k,j\) count ordinary and exceptional positive velocities. All other marks form the fixed bases \(C,B\). Write \(o(n)=n/2^{v_2(n)}\). The constant and the normalized top coefficient give
\[
 W_1(C)=W_3(B),\qquad f W_{k+1}(C)=g W_{j+3}(B),
 \quad f=o(k!),\quad g=o((j+2)!).
\]
Both sides have the same least positive velocity. Take its bottom coefficient. If its groups contain at most \(a,b\) marks, then
\[
 W_2(C)A=3W_4(B)D
\]
for odd positive binary masks \(A,D\) of popcounts at most \(a,b\). Indeed, the two sums of dyadics in those groups occur multiplied by odd coefficients, so their least exponent is equal. Dividing by its dyadic power gives the odd masks. Distinct original exponents give their popcounts. No assumption about the velocity or the bases occurs here.

### The coupled base lift

Suppose \(v_2(k+1)\ne v_2(j+3)\), and put \(s=\min(v_2(k+1),v_2(j+3))\). Necessarily \(f=g\bmod 2^{s+1}\). In fact all marks are even and \(W_d(C)=1\bmod 2^{v_2(d)+1}\). Subject to this initial condition, there is **exactly one pair of compatible base masks modulo every power of two**. To see this, insert a mark of size \(2^e\) at the next undetermined bit, with \(e\ge1\). It changes \(W_d\) by \(d\,2^e W_{d+1}\), and the last moment is odd. The constant identity at bit \(e\) controls the sum modulo two of the two new bits. In the top identity at bit \(e+s\), exactly the bit on the lower-valuation side occurs. All higher marks are invisible to these two tests. This invertible system proves uniqueness by induction and allows direct calculation without assuming that either resulting infinite bit string is finite.

### Finite residue proof for \(k=7\)

The [prime comparison](PrimeTopDegree.md) already gives \(j\le13\) and, when \(8\le j\le13\), exactly six ordinary marks of minimum velocity. For \(j=7\) allow all seven. In every case the exceptional minimum group has at most \(j\) marks.

For precision \(H\), determine the unique base bits at positions \(1,\ldots,H-1\). Put \(x=W_2(C)\) and \(y=3W_4(B)\) modulo \(2^H\). For **every** odd residue \(A\bmod 2^H\) having the permitted ordinary popcount, calculate \(D=xy^{-1}A\bmod 2^H\). Reduction modulo a power of two only removes marks. Thus a minimum exceptional popcount greater than \(j\) rules out the original unbounded identity.

| \(j\) | \(s\) | \(H\) | allowed ordinary popcount | minimum exceptional popcount |
|---:|---:|---:|---:|---:|
| 7 | 1 | 53 | 7 | 8 |
| 8 | 0 | 45 | 6 | 9 |
| 9 | 2 | — | — | initial obstruction \(f=3,\ g=5\bmod8\) |
| 10 | 0 | 55 | 6 | 11 |
| 11 | 1 | 60 | 6 | 12 |
| 12 | 0 | 65 | 6 | 13 |
| 13 | 3 | 65 | 6 | 14 |

Two executable methods check the table. The first traces compatible pairs of bits and decodes the rest uniquely once either popcount is saturated. The second forms elementary symmetric functions explicitly, inverts by lifting one bit at a time, and enumerates every admissible odd ordinary residue. The first checker also gives a surviving residue pair at one bit below each displayed precision. Neither method bounds any actual offset.

The [four-mover and empty-base result](FourPositiveHeights.md) excludes \(j\le4\); the [equal-endpoint obstruction](LogarithmicVelocityRank.md) excludes \(j=5\), since then \(k=j+2\). At \(j=6\), the two odd factorial parts agree and \(s=0\). The empty pair satisfies both base equations. Uniqueness at every depth forces both finite bases empty, and the empty-base theorem rules this out. This accounts for all \(j\).

For the count corollary, \(6\le j\le12\) makes \(j+3\) a non-power of two. The endpoint theorem forces \(k<j+2\) and \(k+1\) a power of two, hence \(k=1,3,7\). The case 1 has only two subset degrees. For \(k=3\), \(W_4(C)=W_1(C)=W_3(B)=1\bmod3\), whereas \((j+2)!\) has higher 3-adic valuation than \(3!\). This contradicts the normalized top coefficient. The theorem handles \(k=7\). Similarly the earlier \(j\ge16\Rightarrow k\ge31\) comparison excludes \(16\le j\le28\) for every ordinary moving count, since \(j+3\) is again not a power of two and \(k<j+2\le30\).

The registered adjacent-support target is due to @kamijyojapan. The factorial moments and earlier triple precedents are credited to @RoaringRagnar, @YizhiJiao and @jknollm. This changes neither submitted residual into a complete proof. [Simultaneous-bit checker](verify-seven-sparse.cjs) · [Independent direct enumeration](enumerate-seven-sparse.cjs) · [Exact results](seven-sparse-check.json)
