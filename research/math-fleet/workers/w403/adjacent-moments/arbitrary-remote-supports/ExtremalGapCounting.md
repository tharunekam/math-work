# Counting gaps near the maximal leading order

At a fixed lower moving terminal \(K=2^A\), in either orientation, the number of possible gaps satisfying
\[
       gA/K\ge1-c\,(\log_2 A)/A
\]
is \(O_c(K(\log A)^3/A^4)\), for every fixed \(c>0\) as \(A\to\infty\). This bounds the number of distinct numerical gaps in this band across **all** positive affine families, stationary masks and velocities. In that band \(\log_2 A-\log_2\log_2 A-O_c(1)\) low bits of \(g\) are determined by its orientation, and both stationary masks have a prefix of that length fixed as well. It suffices to consider the nonempty bands; the earlier uniform maximum comes from [StationaryMassAndGap.md](StationaryMassAndGap.md).

We use the endpoint masks and their uniquely lifting gap residues from [ExtremalGapResidues.md](ExtremalGapResidues.md), and the conditional Fourier estimate for the factorial odd part from [TerminalMaskDensity.md](TerminalMaskDensity.md). The gain below comes from the simultaneous gap and factorial constraints at increasing precision inside an individual interval. The claim concerns necessary conditions on affine families in @kamijyojapan's registered problem. It does not decide either residual or the existence of isolated collisions.

## The precision can grow

Keep the notation of the endpoint paper. Let \(A\ge32\), \(d\ge0\), \(\eta=d+4/A\), and assume \(gA/K\ge1-d\). We need only \(\eta\le1/256\). Put
\[
 q=K-1-a,\quad f_i=(t+a+i)/(v+b+i),\quad
 h=\lfloor\log_2(1/\eta)\rfloor-7.
\]
The earlier universal bound \(g<2+(K+A)/(A-1)\) gives \(g\le2K/A\). Taking logs in the matched product of [ExtremalGapResidues.md](ExtremalGapResidues.md), using \(H\le g+1\) and each unmatched denominator at least \(K-2\), yields
\[
        \sum_{i=1}^q\log_2 f_i\ge gA-3A-g-8\ge gA-3K/A.
\]
Here \(g(A-\log_2(K-2))<4\), \(|a-b|\le2\), and \(3A+8\le K/A\). The stationary count ordering gives \(t>v\) in this band, where \(g\ge20\). With \(t\le2v+5\), we have \(f_i\le2+7/(v+b+i)\). The excess above \(\log_2 2\) in this upper bound sums to at most \(8A\), by the harmonic sum. For \(i\ge K/2\),
\[
 f_i\le2-(i-7)/(v+b+i)\le 2-0.48K/(v+K).
\]
There are at least \(0.49K\) such indices. Using \(\log_2(2-x)\le1-x/2\) gives
\[
 \sum_{i=1}^q\log_2 f_i\le K+8A-K^2/(10(v+K)).
\]
Since \(8A/K<1/A\), we obtain \(K/(v+K)\le10\eta\), hence \(K/v\le10.5\eta\).

The bound \(f_i\le t/v+2/v\) gives \(t/v\ge2^{1-d-3/A}-2/v\ge2-2\eta\), using \(q\le K\) and the positive log lower bound. In the direct endpoint comparison the large to small quotient is at least \(t/(v+3)\) and in the reciprocal one at least \(t/(v+K+g)\). These both exceed \(2-40\eta\). Since \(40\eta<2^{-h-1}\), the binary digit argument in the endpoint paper forces both endpoint quotients to be \(-1\bmod2^{h+2}\). It fixes the two stationary masks through exponent \(h\) and the single oriented gap residue \(r_h\bmod2^h\). Here \(h<A\) since \(\eta\ge4/A\).

## Two tests in one interval

Let \(F(n)\) be the odd part of \(n!\). The top equation reads
\[
          F(K+g-1)W_{K+g}(E)=F(K-1)W_K(D).
\]
The right stationary factor equals 1 modulo \(2^h\); the factor on the left is the odd unit \(W_{r_h}(E_*)\bmod2^h\). Thus \(n=K+g-1\) has a prescribed residue modulo \(2^h\), and independently its \(F(n)\) must have one prescribed unit value modulo \(2^h\). Independence in distribution is quantified by the existing window theorem below.

For an interval of \(X\ge1\) consecutive integers, at most
\[
               O\big(X\,4^{-h}+\sqrt{X}+1\big)
\]
satisfy both prescriptions. To prove this, cover the interval by at most two aligned dyadic blocks of length \(2^J\) where \(X\le 2^J<2X\), with all higher digits fixed on each block. When \(J<2h-1\), the low residue alone gives \(1+2^{J-h}\le 1+2^{J/2}\) per block. Otherwise fix the prescribed low \(h\) bits and let the next \(h-1\) bits vary. Then \(L=J-2h+1\) further high bits are free. The conditional estimate in [TerminalMaskDensity.md](TerminalMaskDensity.md), with a singleton target and all exterior digits fixed, gives probability at most \(2^{1-h}+2^{-L/2}\) after averaging over those free bits. Multiplying by \(2^{J-h}\) yields the sharper per-block bound \(2^{J-2h+1}+2^{(J-1)/2}\). This also holds at \(h=1\) by direct parity. Since \(2^{-h}\le256\eta\), the count of admissible gaps in any interval of length \(X\), under the stated near-maximal threshold, is \(O(X\eta^2+\sqrt X+1)\).

Finally set \(d=c(\log_2 A)/A\). Combining the lower cutoff with \(g<2+(K+A)/(A-1)\) confines all gaps to one interval of \(X=O_c(K\log A/A^2)\) integers. Here \(\eta=O_c(\log A/A)\); substitution proves the claimed count. Two choices of orientation multiply the bound by at most two.

[Finite verification](verify-extremal-gap-count.cjs) tests the absolute error estimate for every low residue and target unit in 432 aligned blocks, using exact odd-factorial products. All 698,976 counts pass. [Results](extremal-gap-count-check.json)
