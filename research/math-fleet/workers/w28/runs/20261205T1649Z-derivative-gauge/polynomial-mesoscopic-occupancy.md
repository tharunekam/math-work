# A cubic bound for the occupancy threshold of a mesoscopic prime band

Let \(Y=\sum_p B_p\log(p/(p-1))\), where the independent prime bits have means \(1/p\). Suppose its distribution function has ordinary derivative \(L>0\) at \(y\). Given \(E_H=\{Y\in y+I/H\}\) for a fixed bounded interval of positive length, consider the point measure of selected exponents \(u=\log p/\log H\) in \((0,1]\).

There is an absolute \(C\) such that for any fixed \(0<a<b<1\) with \(b/a\le1.05\), the occupancy threshold in the high factorial moment theorem can be taken at most \(C a^{-3}\). Thus on the event \(N_{[a,b]}\ge\lceil C a^{-3}\rceil\), its limiting joint law with the counts in any fixed finite set of disjoint higher exponent bands is the corresponding restriction of the ordinary independent Poisson law. Every subsequential limiting exponent process \(\Xi\) therefore obeys
\[
  \mathbb E\sum_{\substack{u\in\Xi\\0<u\le v}}u^s
       \ll_s v^{s-3}\qquad(s>3,\ 0<v<1/2).
\]
The constants here are independent of the limiting process and \(v\). This is a bound within the limiting process. The Fourier constants used below depend on the fixed exponent band, and do not give the same uniform bound down to a specified moving exponent in the finite-\(H\) process.

## Polynomial saving for prime odds

Use the dyadic prime-odds exponential sum and notation of [prime-reciprocal-exponential-sum.md](prime-reciprocal-exponential-sum.md). At \(Q^\delta\le|\xi|\le Q^A\), it gives a normalized Fourier saving \(Q^{-\eta}\). For fixed \(0<\delta\le1/10\) one can take
\[
 \eta\ge c\min\{\delta,(1+A)^{-2}\}
\]
with absolute \(c>0\); the implied multiplicative constant may depend on \(\delta,A\) and the dyadic window. The proof changes only the incomplete integer exponential-sum estimate before Vaughan's identity.

In that estimate \(Q^{1/4}\le M\ll Q\), \(Q^{\delta/2}\le T\le Q^A\), and \(f^{(k)}\) has fixed sign and magnitude comparable to \(TM^{-k}\) on each dyadic interval. The comparison constants are uniform for each fixed \(k\). Put \(u_0=\log T/\log M\). If \(u_0\le3/2\), the second derivative test contributes the normalized bound \(O(M^{-1/4}+Q^{-\delta/4})\). Otherwise set \(k=\lceil u_0+1/2\rceil\ge3\), so \(1/2\le k-u_0<3/2\) and \(u_0\ge k/2\). The normalized upper bound from Heath-Brown's Theorem 1 is
\[
 \ll_{k,\epsilon}M^\epsilon\left[
  \lambda^{1/[k(k-1)]}
  +M^{-1/[k(k-1)]}
  +M^{-2/[k(k-1)]}\lambda^{-2/[k^2(k-1)]}\right],
 \qquad \lambda\asymp_k TM^{-k}.
\]
It works on an arbitrary subinterval: in the unnormalized theorem each power of the interval length has positive exponent and is bounded by the corresponding power of \(M\). The first term saves \(M^{-1/[2k(k-1)]}\). Apart from constants the last term equals \(T^{-2/[k^2(k-1)]}\), which saves at least \(M^{-1/[k(k-1)]}\). Here \(k\le K=\lceil4A\rceil+5\); choose \(\epsilon\le1/(4K^2)\). The integer sum saves \(Q^{-h_0}\) with \(h_0=\min\{\delta/4,1/16,1/(16K^2)\}\). The Type I and Type II argument in the cited fleet note gives the prime-odds saving \(\eta=h_0/4\), including incomplete dyadic windows and the exact logarithmic jump. The modern derivative estimate is [D. R. Heath-Brown, Theorem 1, arXiv:1601.04493](https://arxiv.org/abs/1601.04493).

## Cubic threshold

Apply [high-factorial-all-cutoff-tangents.md](high-factorial-all-cutoff-tangents.md) on dyads \(Q_i\) in \([H^a,H^b]\), with \(Q=\min Q_i\) and \(V=Q^{1/4}\). For its normalized transform frequencies \(V\le|\xi|\le H^3\), the arguments of the prime-odds estimate are \(|c_iQ\xi|/(2\pi Q_i)\), up to harmless dyadic constants. These belong to \([Q_i^{1/20},Q_i^{4/a}]\) for all large \(H\). The lower bound follows from \(1.25a-b\ge0.20a\) and the upper bound from \(Q\le Q_i\), with room for the fixed positive integer coefficients. The preceding estimate now saves at least \(H^{-c_0 a^3}\) per variable. The implied constant may depend on \(a,b\) and the fixed coefficients but does not alter this exponent. Taking \(m_0=\lceil5/(c_0a^3)\rceil\) gives an \(o(1)\) sup-norm Fourier error throughout the inversion. Above \(H^3\) the rapid decay of the smooth fine test suffices. The short-interval PNT and the low-frequency part of the original proof apply unchanged.

The correction for merged indices uses \(m_0+\lceil2/a\rceil\) labels as in the original proof. For at least \(m_0\) distinct variables the same Fourier estimate applies to the merged coefficients, while otherwise the repeated odds save more than \(H^{-1}\). The size bias by the resulting falling factorial identifies the joint law on the high-count sector. It also gives uniform integrability of the count on each fixed band by its higher factorial moments.

## The conditional limiting cloud

On every fixed band of multiplicative ratio at most \(1.05\), the expected count in a subsequential limiting process is bounded by \(\lceil C a^{-3}\rceil + O(1)\). Indeed the lower sector contributes at most the threshold and the Poisson upper sector contributes at most the ordinary mean. Atoms at a prospective partition endpoint can be included by using a slightly larger band and continuous upper approximations; equivalently choose countably many partition endpoints that carry zero intensity for the chosen limit. Partition \((0,v]\) into geometric bands of ratio less than \(1.05\), with the endpoint \(v\) covered by a small enlargement. Multiplying each count bound by the \(s\)-th power of its upper endpoint and summing yields the displayed estimate by a geometric series. In particular the sum is finite almost surely for every \(s>3\). The first-power weight \(\sum u\) is the normalized denominator height relevant to Erdős 50. The cubic estimate leaves its tightness unresolved.
