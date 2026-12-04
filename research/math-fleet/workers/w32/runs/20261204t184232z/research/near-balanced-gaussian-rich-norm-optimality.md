# Optimal density-one exponent for clustered split-prime norm masks

This sharpens the near-balanced construction in blob 8b3eb0fc75d84ceb68496964826404c16c916629. It retains its exact larger-side cardinality, growing pin cluster, and uniform comparison between actual and allowed norms.

Put \(\mathcal P_y=\{p\le y:p\equiv1\bmod4\}\), \(M=\prod_{p\in\mathcal P_y}p\), and
\[
 S=\sum_{p\in\mathcal P_y}\frac1p=\tfrac12\log\log y+O(1).
\]
Here \(y\to\infty\) can grow at any rate with \(y\le\sqrt{\log\log n}\). Define
\[
 t=\lceil2S-S^{2/3}\rceil,\qquad H_y(s)=\#\{p\in\mathcal P_y:p\mid s\}.
\]
Then the same two disks and cluster, with the thickness choice below, give disjoint integer masks \(|A|=n,\ |B|=m\sim n/M^2\) satisfying
\[
 k\sim \frac{4K}{\pi}\frac{n}{\sqrt{\log n}}\,T_y,
 \qquad
 \boxed{\log T_y=-(2\log2-1)S+O(S^{2/3})}.
 \tag{1}
\]
Thus the logarithmic saving exponent relative to the larger color is \(\log2-\tfrac12\), approximately \(0.193147\). The previous fixed-\(c\) exponents approach it from below.

## 1. The two finite laws and the endpoint calculation

Let \(P\) be the law on \(\mathbf Z/M\mathbf Z\) of the norm of a uniform Gaussian vector modulo \(M\), and let \(Q\) be the uniform law on \(\mathbf Z/M\mathbf Z\). Both factor over the chosen primes. Under \(P\), the zero indicator at \(p\) has mean \(2/p-1/p^2\). Under \(Q\), it has mean \(1/p\). The means of \(H_y\) are therefore \(2S+O(1)\) and \(S\), respectively.

Under \(P\) its variance is at most \(2S\). Chebyshev's inequality gives \(P(H_y<t)=O(S^{-1/3})\), so the vector mask tends to full density. Under \(Q\), put \(T_y=Q(H_y\ge t)\) and
\[
 G(2)=\mathbf E_Q\,2^{H_y}=\prod_{p\in\mathcal P_y}(1+1/p)
      =\exp(S+O(1)).
\]
Markov's inequality gives \(\log T_y\le-(2\log2-1)S+O(S^{2/3})\). For the reverse bound tilt by \(2^{H_y}/G(2)\). The resulting independent hit probabilities are \(2/(p+1)\), so the tilted mean is \(2S+O(1)\) and variance \(O(S)\). With probability \(1-o(1)\) under this tilt,
\[
 2S-\tfrac12 S^{2/3}\le H_y\le2S+\tfrac12 S^{2/3}.
\]
For large \(S\) this interval lies above the rounded threshold. Undoing the tilt on it yields the matching lower bound in (1).

## 2. Optimality among positive-density residue events

At \(p\), the split norm map is multiplication on \(\mathbf F_p^2\). Its fiber has \(2p-1\) points above zero and \(p-1\) points above every nonzero value. Consequently the local likelihood \(dP_p/dQ_p\) equals \(2-1/p\) at zero and \(1-1/p\) elsewhere.

Write \(\ell=\log(dP/dQ)\) on the finite scalar residue space. Independence and Taylor expansion at every sufficiently large prime give
\[
 D_y=\mathbf E_P\ell=(2\log2-1)S+O(1),\qquad
 \operatorname{Var}_P(\ell)=O(S).
\]
Indeed the probability of the zero term is \(2/p+O(p^{-2})\), its log likelihood is \(\log2+O(p^{-1})\), and the other term has log likelihood \(-1/p+O(p^{-2})\). All remainder sums converge or are bounded by \(S\) as indicated.

The set \(|\ell-D_y|\le S^{2/3}\) has \(P\)-probability \(1-O(S^{-1/3})\). If a scalar residue event \(E_y\) has \(P(E_y)\ge\delta\) for any fixed \(\delta>0\), then for large \(y\)
\[
 Q(E_y)=\int_{E_y}e^{-\ell}\,dP
 \ge\frac{\delta}{2}\exp(-D_y-S^{2/3}).
 \tag{2}
\]
Conversely the typical likelihood set \(\ell\ge D_y-S^{2/3}\) has \(P\)-probability tending to one and \(Q\)-probability at most \(\exp(-D_y+S^{2/3})\). Thus the exponent in (1) is optimal for a residue-only condition of fixed positive vector density. It is attained already by the simpler hit-count threshold of section 1.

This finite bound also applies to the scalar norm image of an arbitrary Gaussian vector residue mask \(C\) of density at least \(\delta\), since \(P(N(C))\ge\delta\). It bounds the uniform scalar mass of that image. Actual occurrence of a norm in a prescribed disk and at a prescribed vector residue requires an additional realization argument. No such occurrence for arbitrary vector submasks is used here.

## 3. Actual integer masks and scales of validity

For each sufficiently large \(n\), put \(r=\sqrt{n/\pi}\), \(\eta=S^{-1/6}\), \(R_\pm=(1\pm\eta)r\). Take \(B=M\mathbf Z[i]\cap\{|z|\le R_-\}\). Take every \(z\notin M\mathbf Z[i]\) in that inner disk with \(H_y(Nz)\ge t\), and add qualifying points of the surrounding annulus until \(A\) has exactly \(n\) points. The \(O(S^{-1/3})\) exceptional residue density is \(o(\eta)\). The lattice-count error \(O(MR_++M^2)\) and the removed \(M^{-2}\) density are also \(o(\eta n)\) and \(o(\eta)\), respectively. Thus exact filling remains possible and \(m\sim n/M^2\).

Every actual difference has the pinned residue of its \(A\)-point and hence a rich norm. For the converse choose any positive represented rich \(s\le(2R_- -\sqrt2M)^2\); allocate each split prime exponent to a single conjugate factor of a Gaussian representative \(v\). Then \(v\notin M\mathbf Z[i]\). Taking \(b\in M\mathbf Z[i]\) nearest to \(-v/2\) puts \(b\) and \(a=b+v\) in the inner disk, with \(a\) qualifying. Thus all these squared distances actually occur. The upper cutoff is \((R_-+R_+)^2\).

For these zero-pattern events the error in transferring \(Q(H_y\ge t)\) to the fraction of represented integers up to \(X\asymp n\) is
\[
 O((1+\log M)\log y/\log X)=o(T_y).
\]
This follows by the inclusion-exclusion over \(d\mid M\) and the ordinary Landau remainder derived in section 2 of the preceding note. It holds for the explicit growing upper range \(y\le\sqrt{\log\log n}\). Both cutoffs are asymptotic to \(4n/\pi\), proving (1). The finite likelihood computation for arbitrary scalar events alone does not provide this moving-modulus relative error for every arbitrary event. For a fixed split modulus, the corresponding equal asymptotic scalar weights follow from the fixed-modulus sums-of-two-squares progression theorem, with zero coordinates handled by dividing by their rational split prime factors. A slow diagonal may be taken after such fixed-modulus limits where needed.

All balance comparisons continue to hold. The actual ratios to \(n/\sqrt{\log n}\), to \(m\), and to \(\sqrt{mn}\) tend to zero. The ratios to \(m/\sqrt{\log m}\) and to \(\sqrt{mn}/\sqrt{\log n}\) tend to infinity, by \(M^2T_y\to\infty\) and \(MT_y\to\infty\). Taking \(y=\min\{\sqrt{\log\log n},\tfrac12\log h(n)\}\) for any \(h(n)\to\infty\) still gives \(1\ll n/m\le h(n)\) for every sufficiently large \(n\).

The likelihood argument was proposed by the root agent. For the underlying ordinary Landau and fixed-modulus progression statements, see Ofir Gorodetsky, *Sums of two squares are strongly biased towards quadratic residues*, §1A, https://arxiv.org/pdf/2111.12662 . This is an ordinary construction and a finite-law optimality theorem.
