# Gap lengths excluded at every moving order

For @kamijyojapan's registered odd-cardinality target let \(\mathcal G\) be the set of gaps \(g=Q-K>0\) from a nonconstant positive affine collision, allowing all fixed masks and positive moving velocities. Then
\[
  \limsup_{x\to\infty}|\mathcal G\cap[1,x]|/x\le 1/6 .
\]
The explicit exclusion described below has natural density \(5/6\) among all positive gap lengths. The [separate moving-order theorem](MovingOrderBand.md) gives the density-zero result for the larger terminal orders, which count a different quantity.

First exclude every odd \(g\) by the registered parity theorem. For an even \(g\) with \(s=\nu_2(g)\), exclude it when
\[
   \log_2 g\ge2^{s+2}\quad\text{and}\quad
   \operatorname{oddpart}((g-1)!)\not\equiv1\pmod{2^{s+1}} .
\]
Indeed for \(K=2^A\ge16\), the prior theorem implies \(g<2+(K+A)/(A-1)\le 2K/(A-1)\), using \(K\ge3A-2\). Also \(A>\log_2g\). Thus \(A-1\ge2^{s+2}\) under the size hypothesis, which gives \(K>2^{s+1}g\). For \(1\le i<g\), factoring out \(2^{\nu_2(i)}\) shows that the odd parts of \(K+i\) and \(i\) coincide modulo \(2^{s+1}\). The zero-offset odd part is one. Since \(g<K\), \(\nu_2(Q)=s\), and the necessary top residue now reads
\[
     1\equiv \prod_{i=0}^{g-1}\operatorname{oddpart}(K+i)
       \equiv\operatorname{oddpart}((g-1)!)\pmod{2^{s+1}}.
\]

For fixed \(s\) the size condition omits only finitely many gaps. Conditional on the progression \(g\equiv2^s\bmod2^{s+1}\), the factorial-unit equidistribution in [EvenTerminalOrders.md](EvenTerminalOrders.md) gives frequency \(2^{-s}\) for residue one. The progression has density \(2^{-s-1}\). The entire remaining tail \(s\ge t\) consists of multiples of \(2^t\); thus passing to the sum over all fixed valuations is justified. The total surviving density is exactly \(\sum_{s\ge1}2^{-2s-1}=1/6\). This is an upper bound for possible gaps, with no assertion that a surviving gap occurs.

Likewise, in the shell with fixed \(K=2^A\), the prior bound is \(g<B_A=2+(K+A)/(A-1)\). For each fixed \(s\) and large \(A\) we have \(K>2^{s+1}B_A\); the stabilization test then holds throughout this interval. The same density count and geometric tail give at most \((1/6+o(1))K/A\) possible larger orders in that dyadic shell. These necessary facts concern unbounded affine families. Isolated numerical coincidences remain part of the registered residuals.

[Arithmetic replay](verify-terminal-gap-filter.cjs) · [Exact result](terminal-gap-filter-check.json)
