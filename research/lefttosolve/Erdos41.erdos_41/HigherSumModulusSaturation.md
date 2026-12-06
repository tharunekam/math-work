# Saturation and near-injectivity of higher sumsets modulo moving moduli

Let \(A\subset\mathbb Z\) be an \(n\)-site \(B_h\) row of diameter \(X\le Dn^h\), and let \(1\le k\le h\). Suppose that for every \(1\le r\le k\) there is an integer \(\ell_r\ge1\) with
\[
                      h-k\ \le\ r\ell_r\ \le\ k.
\]
Then for every positive integer modulus \(M\),
\[
             |kA\bmod M|\ \ge\ c_{h,D}\min(M,n^k).
\]
More precisely, put \(\ell_*=\max_r\ell_r\). For \(M\ge n^k\) the fraction of distinct physical \(k\)-sum labels that have any other label in the same residue class is at most
\[
                    C_{h,D}(n^k/M)^{1/\ell_*}.
\]
In particular every sequence of super-\(n^k\) moduli preserves \((1-o(1))\binom{n+k-1}{k}\) singleton unordered \(k\)-sum labels.

The divisibility condition is equivalent to the simple threshold \(k\ge\lfloor 2h/3\rfloor\) for \(h\ge2\). Indeed it is equivalent to \(h-k\le\lfloor k/2\rfloor+1\). Necessity follows by taking \(r=\lfloor k/2\rfloor+1\), whose second multiple exceeds \(k\). For sufficiency, when \(r\ge h-k\) take its first multiple. Otherwise \(r\le h-k-1\), and the smallest multiple at least \(h-k\) is at most \(h-k+r-1\le 2(h-k)-2\le k\). Checking \(h\bmod3\) gives the stated floor. In particular the threshold covers the quadratic label count for \(B_4\), cubic for \(B_5\), and quartic for \(B_7\). The case \(h=3,k=2\) recovers the orders of the direct, sharper-constant estimate in *QuadraticPairResidueScale.md*.

## Exact primitive counting inequality

Let \(R_r(M)\) count ordered pairs \((P,N)\) of vertex multisets, each of cardinality \(r\), with disjoint vertex supports, such that \(\sum P-\sum N\) is a positive multiple of \(M\). For any integer \(\ell\ge1\) with \(t=r\ell\) and \(e=(2t-h)_+\) (only \(t\le h\) is needed here),
\[
 R_r(M)^\ell
 \ \le\ 2^{2t}(t!)^2\,n^e\,\lfloor tX/M\rfloor .
\]
Independently colour every site red or blue. A primitive record has probability at least \(2^{-2r}\) that all positive sites are red and all negative sites are blue. Keep a colouring retaining at least \(2^{-2r}R_r(M)\) records. An ordered \(\ell\)-tuple of these records has at most \(\lfloor tX/M\rfloor\) possible aggregate displacements, because they are strictly positive multiples of \(M\). Within each multiset take the vertex entries in increasing order with multiplicity, so the aggregate has \(t\) labelled positive positions and \(t\) labelled negative positions.

Fix in advance \(e\) of the positions, and specify their vertex values in at most \(n^e\) ways. For two record tuples of the same assigned values and aggregate displacement, put the positive terms of the first and negative terms of the second on one side, and the complementary terms on the other. Cancelling one coordinate on each side per fixed position leaves \(2t-e\le h\) terms per side. The \(B_h\) property (by padding with a shared vertex if necessary) forces equality as multisets. Restore the fixed positions. Because all positive aggregator vertices are red and all negative ones blue, equality recovers the aggregate positive multiset and the aggregate negative multiset separately. Each can be assigned to its \(t\) ordered positions at most \(t!\) ways. This proves the inequality, including repeated vertices and tuples of repeated records.

Let \(K=\binom{n+k-1}{k}\) and let \(C_k(M)\) count unordered pairs of different physical \(k\)-sum labels occupying the same residue. There is an exact expansion
\[
             C_k(M)=
         \sum_{r=1}^k \binom{n+k-r-1}{k-r} R_r(M).
\]
Every integer \(k\)-sum label has just one vertex multiset. Orient a colliding pair by taking its larger physical label on the positive side, then cancel its common vertex multiset. This gives a unique primitive record of a certain remaining size \(r\). Conversely every primitive record may be padded by any shared multiset of size \(k-r\). Padding is allowed to contain vertices of either residual side. Cancelling the maximal common multiset recovers exactly the pad and the original record.

Put \(z=n^k/M\). Apply the primitive bound at \(t=r\ell_r\). Since \(h-k\le t\le k\), one has \(h-k+(2t-h)_+\le t\). Therefore
\[
       R_r(M)\le C_{h,D}n^r z^{1/\ell_r},\qquad
       C_k(M)\le C_{h,D}n^k\sum_{r=1}^k z^{1/\ell_r}.
\]
Every nonsingleton label contributes to a colliding pair, so the number of such labels is at most \(2C_k(M)\). For \(z\le1\) this yields the claimed near-injectivity. For all \(z\), Cauchy on the residue fibre sizes gives
\[
       |kA\bmod M|\ge K^2/(K+2C_k(M)),
\]
and \(z^{1/\ell_r}\le\max(1,z)\) proves saturation. The argument is finite and uniform in the modulus. In an infinite set of positive lower critical density it holds at every sufficiently large prefix for one fixed diameter constant. It gives no proof of the unrestricted Erdős 41 statement.
