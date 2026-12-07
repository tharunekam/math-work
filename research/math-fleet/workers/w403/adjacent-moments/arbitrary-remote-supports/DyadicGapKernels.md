# Dyadic scalings of a fixed odd terminal gap kernel

Write a positive even terminal gap as \(g=2^s u\), with \(u\) odd and \(s\ge1\). The [uniform small-gap estimate](MovingOrderBand.md) gives \(K=2^A>g\) and \(K/g>(A-1)/2\), independently of all speeds and stationary supports.

**For a density-one set of odd \(u\), only finitely many dyadic scalings \(2^s u\) can occur.** More quantitatively, for each fixed \(T\ge2\), the upper density, among odd \(u\), of admitting *any* scaling with \(s\ge T\) is at most \(2^{-T}\).

Let \(F(n)\) be the odd part of \(n!\), \(J(n)\) the product of positive odd integers at most \(n\), and
\[
    L(u)=\lim_{s\to\infty} F(2^s u-1)
\]
in the dyadic integers. Indeed \(F(2^s u-1)=F(u-1)\prod_{i=1}^s J(2^i u-1)\). Modulo \(2^b\) for \(b\ge3\), every later layer with \(i\ge b\) is one because it is a whole number of complete unit groups. At \(b=2\) all \(i\ge3\) layers are one. Hence \(F(2^b u-1)\) already computes \(L(u)\) modulo each \(2^b,\ b\ge2\).

For fixed \(b\), \(L(u)/F(u-1)\) modulo \(2^b\) depends only on a fixed finite low block of \(u\) (using \(b+1\) low bits suffices in all cases). By [conditional factorial equidistribution](EvenTerminalOrders.md), \(L(u)\) is uniform among all units modulo \(2^b\) as positive odd \(u\) vary, also on every fixed admissible low progression of \(u\). Thus \(L(u)=1\) is a density-zero condition.

For a fixed \(u\), an infinite sequence of admissible increasing \(s\) would have \(K/g\to\infty\). At any fixed precision \(b\) the top ratio then agrees with \(F(g-1)\) modulo \(2^b\), by the odd-factor comparison in [the gap-length theorem](AdmissibleTerminalGaps.md). The top equation requires that residue to be one for \(s\ge b\). Hence \(L(u)=1\). More explicitly, if \(L(u)\ne1\bmod2^b\), no \(s\ge2^b\) can work: \(A>s,\ K/g>(A-1)/2\ge 2^{b-1}\), sufficient for the odd factors at \(K+i\) and \(i\) to agree modulo \(2^b\) for \(1\le i<g\). Each odd part with a finite failed precision therefore has an effective last possible exponent.

For the quantitative assertion, let \(b=T+1\). For every sufficiently large odd \(u\), the inequality \(K/g>2^T\) holds uniformly in \(s\), since \(A>\log_2u\). Whenever \(s\ge T\), the residue \(F(2^s u-1)\) equals \(L(u)\) modulo \(2^{T+1}\), as its first omitted layer is at index at least \(T+1\ge3\). The necessary condition becomes \(L(u)\equiv1\bmod2^{T+1}\), with frequency \(2^{-T}\) among odd \(u\). At \(s=1\) the second layer contributes three modulo four, so \(F(2u-1)\equiv-L(u)\bmod4\). Consequently for all sufficiently large odd \(u\) with \(L(u)\equiv5\bmod8\), no exponent \(s\ge1\) can work. This gives an explicit density \(1/4\) of odd parts excluded at every scale, up to finitely many small \(u\).

## Exact all-kernel tests for the first four scales

The first four limiting congruences hold for every allowed ray, without any exceptional small \(u\). For \(g=2\) the only odd kernel is one. For \(g\ge20\) the stationary table forces \(K\ge512\). At \(A\ge10\), the width bound gives \(g<K/8\) because \((A-9)K\ge24A-16\). For \(A=9\) it gives \(g<68\), so any multiple of eight has \(g\le64\); all the \(i<g\) still have valuation small enough for comparison modulo sixteen. The width also gives \(g<K/4\) for every possible \(g\ge20\). Consequently the terminal congruences at scales \(s=1,\ s\ge2,\ s\ge3\) give respectively \(L(u)\equiv3\bmod4,\ L(u)\equiv1\bmod8,\ L(u)\equiv1\bmod16\), with the first statement used only at \(s=1\).

For \(s\ge4\), \(K\ge16g\) would likewise give \(L(u)\equiv1\bmod32\). If \(K<16g\), then \(A\le17\): for \(A\ge18\), \((A-17)K\ge48A-32\) makes the width at most \(K/16\). Enumerating multiples of sixteen with \(9\le A\le17,\ K/16<g<2+(K+A)/(A-1)\) yields 75 pairs. Just one, \(A=15,\ g=2224\), has \(L(u)\not\equiv1\bmod32\) and passes the actual top factorial test modulo 32. There \(q\ge32765,\ 2222\le d\le2226\), so \(q(q-1)/(4d)>2^{16}\) and \(16d>q+A+1\), contradicting the [sharper necessary inequality](StationaryMassAndGap.md). This gives \(L(u)\equiv1\bmod32\) for every admissible \(s\ge4\).

Thus \(L(u)\equiv3\bmod4\) allows only \(s=1\); \(L(u)\equiv5\bmod8\) excludes every scale; \(L(u)\equiv9\bmod16\) allows only \(s=2\); \(L(u)\equiv17\bmod32\) allows only \(s=2,3\); and \(L(u)\equiv1\bmod32\) requires \(s\ge2\). The five classes have respective odd-kernel densities \(1/2,1/4,1/8,1/16,1/16\). These are necessary filters. [Small-power comparison](verify-gap-kernel-window.cjs) · [Result](gap-kernel-window-check.json)

## All scales of the first 64 odd parts

For each odd \(1\le u\le127\), find the least \(b\ge2\) with \(L(u)\ne1\bmod2^b\). All have a witness by \(b=9\). Check \(1\le s\le 2^b\) as follows. Put \(m=\min(b,s+1),\ h=\lceil\log_2u\rceil\). For \(A\ge s+h+m-1\), the ratio is \(F(g-1)\bmod2^m\), because \(s+h-1=\lfloor\log_2(g-1)\rfloor\). If this passes, retain \(s\) conservatively. Otherwise only \(A\ge\max(4,s+h)\) below that cutoff can contribute. Check the proved width and the \(K\le256\) restrictions, then compare \(F(K+g-1)\) and \(F(K-1)\) modulo \(2^{\min(20,s+1)}\). No large \(A\) or large \(s\) is omitted. The condition \(g\le18\) uses [the independently proved exclusion](MovingOrderBand.md) of all such gaps except two.

The [binary-window solver](verify-odd-gap-kernels.cjs) and an [independent odd-factorial-layer implementation](verify-odd-gap-kernels.py) agree on all 64 lists. Only 81 pairs \((u,s)\) remain, all with \(s\le8\). There are no possible scalings at all for \(u=3,13,25,29,43,49,57,61,97,113,121,125\). For instance the only surviving scaling of \(u=7\) gives gap \(28\), and of \(u=9\) gap \(36\). The [complete table](odd-gap-kernels-check.json) records the necessary possibilities, not existence. The registered residuals also allow individual equalities outside affine families.
