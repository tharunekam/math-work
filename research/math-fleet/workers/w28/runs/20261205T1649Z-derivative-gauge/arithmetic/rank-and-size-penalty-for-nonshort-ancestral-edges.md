# Rank, terminal size, and the number of nonshort edges in the entire ancestry

Fix \(0<x<1\) and \(0<\theta<1\). Assume either \(x\) is rational or the ordinary Euler distribution has bounded upper symmetric density at \(x\). For squarefree positive \(m\) with \(R_m=\varphi(m)/m>x\), order all its prime factors increasingly. Every prefix \(v\) has \(R_v>x\); write \(s=T_v=(R_v-x)^{-1}\), \(Q_v=1+xs\). Let \(N_\theta(m)\) count all steps \(v\mapsto vp\) for which \(w=p-Q_v\ge s^\theta\), including any that precede the fixed lower cutoff in the registered short-row model. For some explicit \(\lambda_\theta<1\),
\[
 \log T_m\ll_x 2^{\omega(m)}\lambda_\theta^{N_\theta(m)},\qquad
 \log(2m)\ll_x 2^{\omega(m)}\lambda_\theta^{N_\theta(m)}
                 \quad\text{if }P^+(m)\le T_m.                          \tag{1}
\]
The constants can also be taken to depend on \(\theta\). One choice is
\(\lambda_\theta=\max((3/4)^{1/6},(1-\theta/4)^{1/4})\).
For the registered genuine short cutoff use \(\theta=4/7\).
In particular a terminal with \(\omega(m)\le\log(\log T_m)/\log2+C\) can have only \(O_{x,\theta,C}(1)\) nonshort steps in its whole ancestry. If it is eligible, its terminal height \(h_m=\log m/\log T_m\) is bounded. More generally for all eligible positive \(m\),
\[
 \frac{2^{\omega(m)}}{\log T_m}\gg_x (1+h_m)\lambda_\theta^{-N_\theta(m)} .
                                                                         \tag{2}
\]
Thus if raw bounded-height escape holds on every large log-time shelf at a positive derivative, raw mass at bounded \(2^{\omega(m)}/\log T_m\) escapes there as well. This implication uses no information about the limiting distribution of the signed short excess.

**Proof.** As in same-prime-parent-multiplicity-at-small-terminal-defect.md, both hypotheses give \(T_v\ll_x v\log(2v)\) for every positive prefix. Split the ordered insertions into blocks ending at an edge with \(p\le2Q_v\), allowing a final tail of \(b\) edges with \(p>2Q_v\). Call the latter edge condition far, throughout the ancestry. Each far step multiplies time by at most 2, while the last prime in a block of \(r\) steps is \(\ll_x2^r T_v\) when \(v\) is the initial prefix. All earlier primes of the block are smaller. With \(a=\log(2v)\) this gives
\[
 a_{\rm new}\le (r+1)a+r\log(2+a)+O_x(r^2).
\]
A preliminary iteration gives \(a_i+1\le C_x^{i+1}\) after \(i\) letters at every checkpoint, since a length-\(r\) update multiplies \(1+a\) by at most \(C_x^r\).

There is a stronger update for adjacent blocks of length one when the first step has \(p-Q_v\ge s^\theta\). In these two steps both primes are at most their own thresholds \(2Q\). The log time after the first is at most \((2-\theta)\log s+O_x(1)\) by \(T_{vp}=sp/(p-Q_v)\) and \(p\ll_x s\). Thus after both steps
\[
 a_{\rm new}\le a+(3-\theta)\log s+O_x(1)
              \le (4-\theta)a+O_x(\log(2+a)).
\]
Let \(F\) be the total number of far steps in the path and \(M\) the number satisfying both \(p\le2Q_v\) and \(p-Q_v\ge s^\theta\). Then \(N_\theta\le F+M\). Of these \(M\) designated block ends, at most \(2F+1\) fail to be a singleton followed immediately by a singleton: each nonsingleton block charges an earlier far step and only one final endpoint can lack a following singleton. Among the remaining possible consecutive pairs, choose disjoint pairs greedily from left to right. Their number \(B\) is at least \((M-2F-1)_+/2\).

Give a chosen pair growth multiplier \(4-\theta\), and an unpaired block of length \(r\) multiplier \(2(3/2)^{r-1}\ge r+1\). The accumulated product \(P_i\) at every grouped checkpoint is at least \((3/2)^i\): a chosen pair has \(4-\theta\ge 3>(3/2)^2\). The increase of \(a/P_i\) across any group, using the preliminary bound and dividing the error by its multiplier, is \(O_x((i+1)/P_i)\) uniformly in the group length. Summing over distinct indices yields \(a_i\ll_x P_i\). For the terminal noncritical tail of length \(b\), \(T_m\le2^b T_{v_i}\); assigning it multiplier \((3/2)^b\) gives \(\log T_m\ll_x P_i(3/2)^b\). If \(m\) is eligible, each tail prime is at most \(T_m\), so \(\log(2m)\le a_i+b\log T_m\ll_x (b+1)P_i+b^2\ll_x P_i(3/2)^b\) (using the time bound before assigning the tail multiplier). The final product is exactly
\[
 2^{\omega(m)}(3/4)^F(1-\theta/4)^B .
\]
If \(F\ge(F+M)/6\), the far factor is at most \((3/4)^{(F+M)/6}\); otherwise \(B\ge(F+M)/4-1/2\). The two cases prove (1) and (2).

**Actual same-prime and common-divisor counts.** With \(Y<T_m\le2Y,\ L=\log Y,\ e_m=\varphi(m)-xm\), and \(A\) a fixed squarefree divisor, assume \(e_m\le e\), \(h_m\ge H\), \(N_\theta(m)\ge j\) and eligibility. Then
\[
 \#\{m\}\ll_{x,\theta}
 1+\frac{2^{\omega(A)}\lambda_\theta^j e^2Y}{A^2(1+H)L}.
\]
Indeed every \(\varphi(m/A)\) is divisible by a common power of 2 at least a constant times \((1+H)L\lambda_\theta^{-j}/2^{\omega(A)}\), using (2) and rounding down to a power of 2 (or using 1). The determinant spacing and injectivity proof in the preceding same-prime manuscript applies verbatim. In particular, repeated parents of a common top prime must pay the stronger historical factor even if their actual preceding branches differ. No positive lower density is needed in these arithmetic bounds. The previously archived prime-intensity-tilt.md proves the pure-rank bound for \(\log(1/|R_m-x|)\) at all finite-upper-density real centres (and both signs), using a separate reciprocal-sum stopping argument. At rational centres the unconditioned pure-rank bound for \(\log T_m\) is already in sharp-rational-gap.md; the dependence on the number of all nonshort steps and the eligible label size are additional.
