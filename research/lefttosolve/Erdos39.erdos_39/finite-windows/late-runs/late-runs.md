# Runs of late starting exponents in compatible finite Sidon witnesses

Let \(T_k\ge1\) be integers. Suppose every horizon \(M\) has a finite Sidon set \(A\subset[1,M]\) with \(A(n)\ge n^{1/2-1/k}\) whenever \(2<k\le M\) and \(T_k\le n\le M\). A different set is allowed at each horizon. The same argument applies if these conditions are imposed only at a specified set of indices, counting every unspecified index as late.

Fix \(\gamma>0\). Call an exponent early when \(T_k\le(\gamma k\log k)^{k/2}\). All logarithms are natural. Then

\[
 \limsup_{K\to\infty}
 \sum_{\substack{K\le k\le2K\\ k\ \mathrm{early}}}\frac1k\le8\gamma .
\]

There is also a constraint on consecutive runs. Let \(R(K)\) be the largest number of consecutive late integers in \([K,2K]\). When \(0<8\gamma<\log2\), let \(s_\gamma>0\) be the unique solution of
\[
 \frac{1-e^{-s_\gamma}}{s_\gamma}=\frac{8\gamma}{\log2}.
\]
Then
\[
 \liminf_{K\to\infty}\frac{\log K}{K}R(K)\ \ge s_\gamma.
\]
In particular, the lower bound \(\limsup T_k^{2/k}/(k\log k)\ge(\log2)/8\) still holds when the limsup is restricted to perfect squares. It holds on any increasing subsequence with successive gaps \(o(k/\log k)\). None of these conclusions assumes that \(T_k\) is monotone.

## Uniform finite energy

For a large horizon \(M\), put \(L=\lceil\sqrt M(\log M)^2\rceil\). A Sidon set in the horizon has the uniform bound
\[
 \int_L^M A(v)^2\,\frac{dv}{v^2}\le4+o(1).
\]
This is the finite translate-smoothing version of the Erdős thickness argument given in the preceding [starting-scale proof](../starting-scales/starting-scales.md). For completeness, use the mean \(f\) of the indicators of the intervals \([a,a+h]\), normalized by \(h=\lceil\sqrt M\log M\rceil\), summing over \(a\in A\). Each positive difference occurs at most once, and \(|A|\le 2\sqrt M+1\). Thus \(\int f^2\le |A|/h+(h-1)/h=1+o(1)\). For \(F(v)=\int_0^v f(t)\,dt\), the classical integral Hardy inequality gives \(\int (F(v)/v)^2\,dv\le4\int f^2\). The shift \(A(v)\le F(v+h)\) costs a factor at most \((1+h/L)^2\). The numerical constant corresponds to O'Bryant’s thickness estimate. Kevin O'Bryant, [The Thickness of Infinite Sidon Sets](https://arxiv.org/abs/2606.28651).

Write \(u(x)=x\log(\gamma x\log x)/2\), \(H_K=\log K\) and \(M=\lceil e^{u(2K+1)}\rceil\). Use logarithmic coordinates \(t=\log v\). Choose a fixed \(C>2\) and \(J=\lceil K+CK/\log K\rceil\). For all sufficiently large \(K\), \(u(J)>\log L\). Indeed \(u(2K+1)/2-u(K)=(K/2)(\log2+o(1))\), \(2\log\log M=O(\log K)\), and \(u(J)-u(K)=(C/2+o(1))K\). Removing \(K\le k<J\) costs \(O(1/\log K)\) of harmonic mass.

For an early \(a\ge J\) the integrand in these coordinates, \(A(e^t)^2e^{-t}\), is at least \((1-o(1))e^{-2t/a}\) whenever \(u(a)\le t\le\log M\). The same finite set gives all these inequalities. Taking the integer part of \(e^t\) incurs a uniform relative error \(o(1)\).

## Individual costs and gaps

For early \(J\le a\le2K\), the interval \([u(a),u(a+1)]\) contributes
\[
 (1-o(1))\frac{1-\exp(-2[u(a+1)-u(a)]/a)}{2\gamma\log a}
   =\frac{1+o(1)}{2\gamma a},
\]
uniformly in \(a\). The intervals have disjoint interiors. Their sum and the energy bound prove the harmonic-mass assertion, including the omitted initial strip.

For the consecutive-run assertion, suppose along infinitely many \(K\) that \(R(K)\le s K/\log K\), where \(s>0\) is fixed. List the early integers \(a_i\in[J,2K]\) in order and append \(2K+1\) as a right endpoint. Their consecutive spacings \(g_i=a_{i+1}-a_i\) satisfy \(1\le g_i\le sK/\log K+1\), and \(a_1=K+O_s(K/\log K)\). The charge from the one index \(a_i\) continues through the entire interval to \(u(a_{i+1})\). Put
\[
 z_i=\frac{2[u(a_{i+1})-u(a_i)]}{a_i}
     =(1+o(1))\,\frac{g_i\log a_i}{a_i}\le s+o(1).
\]
The estimates follow uniformly from \(2u'(x)=\log(\gamma x\log x)+1+1/\log x\). The interval contributes at least
\[
 (1-o(1))\frac{1-e^{-z_i}}{2\gamma\log a_i}
 \ \ge\ \left(\frac{\phi(s)}{2\gamma}-o(1)\right)\frac{g_i}{a_i},
 \qquad \phi(s)=\frac{1-e^{-s}}s=\int_0^1e^{-st}\,dt.
\]
The last integral shows that \(\phi\) is continuous and strictly decreasing from 1 to 0. Since \(g_i/a_i\ge\log(a_{i+1}/a_i)\), their sum is at least \(\log((2K+1)/a_1)=\log2-o(1)\). Consequently \(\phi(s)\log2\le8\gamma\). Taking every \(s<s_\gamma\) proves the claimed liminf. A subsequence with consecutive gaps \(o(k/\log k)\) meets such a late block for all sufficiently large \(K\), which gives the subsequence consequence after taking \(\gamma\uparrow(\log2)/8\).

## Scope of the verification

The analysis above proves the limiting assertions on paper. The accompanying Lean module proves an exact discrete ingredient for any decreasing nonnegative integer weight sequence. It establishes the prefix-average inequality, the aggregate charge from bounded gaps, and the existence of a long gap when the available integer budget violates that inequality. The native receipt records the three declarations, the exact object, the release and the resulting axioms. The separate exhaustive script checks this finite inequality on short decreasing sequences and three-gap configurations.
