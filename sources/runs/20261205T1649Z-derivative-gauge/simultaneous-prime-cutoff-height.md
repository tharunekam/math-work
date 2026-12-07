# A simultaneous conditional height bound for every prime cutoff

Let \(X=\prod_p(1-1/p)^{B_p}\), \(E_H=\{X\in x+I/H\}\) and \(D_Y=\prod_{p\le Y}p^{B_p}\), for fixed \(x\in(0,1)\) and a bounded interval \(I\) of positive length. Put \(L=\log H,\ \ell=\log L\). If the ordinary distribution function has finite positive derivative at \(x\), then for every \(\epsilon>0\),
\[
 \Pr\left\{\sup_{2\le Y\le H}
   \frac{\ell}{L\log Y}\left(\log D_Y-\frac{L}{2}\right)_+
              >\frac12+\epsilon\ \middle|\ E_H\right\}\longrightarrow0.    \tag{1}
\]
This uniform estimate includes both fixed and moving cutoffs. Its proof combines the adaptive deletion in [rare-pattern-mesoscopic-divisor-packing.md](rare-pattern-mesoscopic-divisor-packing.md) with fixed-band count tightness.

For every fixed \(\theta>0\) the ordinary full prefix count \(N_H=\sum_{p\le H}B_p\) satisfies
\[
                     \Pr\{N_H\ge\theta L/\ell\}\le H^{-\theta+o(1)} .
\]
Indeed \(\lambda=\sum_{p\le H}1/p=O(\ell)\); the exponential moment bound gives \((e\lambda/k)^k\) at \(k=\lceil\theta L/\ell\rceil\), and \(\log(k/(e\lambda))=\ell-O(\log\ell)\).

Fix \(0<\delta<1/2\) and \(2\le Y\le H^\delta\). If
\(\log D_Y\ge L/2+\theta L\log Y/\ell\), greedy selection from its factors finds a divisor \(w\in[\sqrt H/Y,\sqrt H]\). After deletion, the residual prefix \(D'_Y\) satisfies \(\log D'_Y\ge\theta L\log Y/\ell\); hence its ordinary prime count through \(H\) is at least \(\theta L/\ell\). The eligible Euler ratios of the inserted \(w\)'s are distinct rationals with denominator at most \(\sqrt H\) in an interval of length \(O_{x,I}(1/H)\). For each fixed successful residual configuration there are \(O_{x,I}(1)\) eligible insertions, each with Bernoulli odds at most \(O_x(Y/\sqrt H)\). Thus, uniformly in \(Y\) in the displayed range,
\[
 \Pr\{E_H,\log D_Y\ge L/2+\theta L\log Y/\ell\}
        \ll_{x,I} H^{-1/2+\delta-\theta+o(1)}.                             \tag{2}
\]
The \(o(1)\) comes from the count tail and is independent of \(Y\).

Given the error allowance in (1), first choose \(\theta>1/2\) strictly below \(1/2+\epsilon\), and then choose \(\delta<\theta-1/2\). Since \(\Pr(E_H)\asymp_{x,I}1/H\), (2) has a power saving under conditioning. Discretize \(\log Y\) geometrically from \(\log2\) to \(\delta L\) by ratios at most \(1+\eta\), with \(\eta>0\) small enough that \(\theta(1+\eta)<1/2+\epsilon\); include both endpoints. There are \(O_\eta(\ell)\) entries. By monotonicity of \(D_Y\), the union bound at the grid entries proves (1) for \(Y\le H^\delta\), with a strict margin left if desired.

For \(H^\delta\le Y\le H\), the unnormalized ratio \((\log D_Y-L/2)_+/\log Y\) is bounded by its value at \(H^\delta\) plus \(N_{[H^\delta,H]}\): each additional marked prime through \(Y\) contributes at most \(\log Y\). The latter count is tight under the conditioning. This follows by covering \([\delta,1]\) by finitely many fixed narrow exponent bands and using [high-factorial-all-cutoff-tangents.md](high-factorial-all-cutoff-tangents.md) together with the ordinary upper-end process. Its product with \(\ell/L\) tends to zero in probability. This proves the full supremum bound.

In particular every moving \(Y\) with \(\log Y/\ell\to\infty\) and \(Y\le H\) obeys the conditional upper bound \(\log D_Y\le(1/2+o_P(1))(L/\ell)\log Y\), in the one-sided probability sense of (1). For fixed \(s>1,\ c>0\), set
\(\log Y=cL^{1-1/s}\ell^{1/s}\). Then
\[
 \sum_{p\le Y}B_p\left(\frac{\log p}{L}\right)^s
 \le \left(\frac{\log Y}{L}\right)^{s-1}\frac{\log D_Y}{L}
 \le c^s/2+o_P(1).
\]
For \(s=3\) the cutoff is \(\log Y=cL^{2/3}\ell^{1/3}\), supplementing the fixed-exponent cubic estimate by an upper bound for the actual finite-\(H\) process at its small-prime end. The interval between that scale and every fixed positive exponent is still available for escaping mass.
