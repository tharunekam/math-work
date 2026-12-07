# Rational-window mass with two independently varying Euler factors

For a squarefree label \(m\) put \(R_m=\phi(m)/m\). In the ordinary Euler model the bits \(B_p\) are independent, with probability \(1/p\) of one. Write \(m_Z=\prod_{p\le Z}p^{B_p}\), \(R=\prod_p(1-1/p)^{B_p}\) and \(V(Z)=\prod_{p\le Z}(1-1/p)\). The exact atom of the prefix law is \(V(Z)/\phi(m)\). Take \(x=a/b\in(0,1)\) in lowest terms and \(H\to\infty\). A right hit means \(0<R_m-x\le D/H\), where \(D>0\) is fixed. For a rational not of the form \(R_n\), the two-sided window is \(|R_m-x|\le D/H\). All occurrences of \(o(1)\) permit the fixed parameters in the hypotheses.

## Ordinary law

Suppose \(P=(\log H)^{1+o(1)}\), or more generally \(2\le P\le(\log H)^{1+o(1)}\), and \(Z\le H^B\) for fixed \(B>0\). Write \(N=\#\{p\mid m_Z:p>P\}\). Uniformly in these cutoffs, given the upper envelope for \(P\),

\[
 \Pr(\text{hit},N\le2)\le H^{-1+o(1)},\qquad
 \Pr(\text{hit},N\le3)\le H^{-2/3+o(1)}. \tag{1}
\]

Both window conventions above apply. The same bounds hold for the full random product if \(N\) counts only \(P<p\le H^{1-\epsilon(H)}\), where \(0\le\epsilon(H)\to0\). Strict right-sided hits are required at an attained rational. Examples of two-sided centres are \(3/4\) and \(5/8\), since a squarefree Euler ratio has squarefree reduced denominator.

The earlier W28 manuscript *A fixed-power bound with any bounded number of primes above a polylogarithmic cutoff*, Git blob 50ba6ff781fcaafa0edda29da7daa5573d99c11f, gives \(H^{-1/2-\delta(A,J)}\) for arbitrary fixed \(A,J\), \(P\ll(\log H)^A\). The exponents here use \(A=1+o(1)\) and up to three rough primes. The proof also gives an unrestricted-rank two-factor result under the rational approximation hypothesis below.

## A factor count allowing composite packets

Fix \(B'>0\) and a family of at most \(H^{o(1)}\) possible squarefree cores \(v\le H^{B'}\). Use pairwise coprime squarefree \(v,d_1,d_2\), each factor at most \(H^{B'}\), with \(m=vd_1d_2\). Let \(A_i,B_i\) be positive integers at most \(H^{o(1)}\) and put \(k_i=B_i\phi(d_i)-A_i d_i\), with \(0<|k_i|\le H^{o(1)}\). All allowed values can vary with the label, subject to the indicated common envelopes. Write \(\alpha_i=A_i/B_i\).

Count all factorizations satisfying the hit and the following three inequalities:
\[
 R_v\alpha_1\alpha_2\ne x,\quad
 R_vR_{d_1}\alpha_2\ne x,\quad
 R_v\alpha_1 R_{d_2}\ne x.                                      \tag{2}
\]
The sum of \(1/\phi(m)\) over the resulting factorizations is \(H^{-1+o(1)}\) as an upper bound. In particular this bounds their full prefix mass and also allows multiplicities. For a right hit, (2) is automatic if \(k_1,k_2<0\), so both actual ratios lie below their respective rationals. For a two-sided hit at a nonattained rational it is also automatic if \(\alpha_i=R_{w_i}\) for squarefree seeds satisfying \((v,w_1w_2)=(w_1,w_2)=(d_1,w_2)=(d_2,w_1)=1\). The unbounded-rank assertion pertains to the internal prime counts of \(d_1,d_2\); their approximation hypothesis and polynomial height are essential to this proof.

Set \(c=b\phi(v)\), \(s=cA_1A_2-avB_1B_2\), \(j=b\phi(m)-am\). Then the exact identity is
\[
 (s d_1+c A_2k_1)(s d_2+c A_1k_2)
 =c^2 A_1 A_2 k_1k_2+s(B_1B_2 j-c k_1k_2).                      \tag{3}
\]
Indeed \(B_1B_2 j=s d_1d_2+cA_1 k_2 d_1+c A_2 k_1 d_2+c k_1k_2\). The first inequality in (2) gives \(s\ne0\). The first factor on the left is \(B_1d_1(c R_{d_1}A_2-avB_2)\) and the second is \(B_2d_2(c A_1R_{d_2}-avB_1)\). Thus the other two inequalities give a nonzero integer on the right of (3).

Fix \(v,A_i,B_i,k_i\), and take dyads \(d_i\in[D_i,2D_i)\). The number of nonzero integers \(j\) with \(|j|\le4bD\,vD_1D_2/H\) is \(O_D(bvD_1D_2/H)\), including if the upper bound is less than one. At fixed \(j\), coefficients and RHS are of polynomial height in \(H\). The number of signed ordered factor pairs of its nonzero RHS is at most \(2\tau(|\mathrm{RHS}|)=H^{o(1)}\) by the elementary divisor bound. Each pair determines both \(d_i\) since \(s\ne0\). Every hit has \(\phi(m)\ge (x/2)vD_1D_2\) for large \(H\). The reciprocal cost per dyadic pair is \(H^{-1+o(1)}\). Summing over \(O_{B'}(\log^2H)\) dyad pairs, the \(H^{o(1)}\) small-integer choices and the permitted cores proves the claim. The divisor bound used here follows for each fixed \(\eta>0\) by \(t+1\le p^{\eta t}\) for \(p\ge2^{1/\eta}\) and a finite constant for the smaller primes.

## Small cores and the rough-prime cases

Let \(v\) be the selected core with all primes at most \(\min(P,Z)\). For each fixed \(0<\eta<1\),
\[
 \mathbb E v^{1-\eta}\le \exp\!\left(\sum_{p\le P}p^{-\eta}\right)
 =H^{o(1)}.
\]
The same bound on \(\prod_{p\le P}(1+p^{-\eta})\) gives \(\#\{v\le H:P^+(v)\le P,\ v\text{ squarefree}\}\le H^{\eta+o(1)}\). Letting \(\eta\downarrow0\) gives \(H^{o(1)}\) such cores and \(\Pr(v>H)\le H^{-1+o(1)}\). The constants and the order of limits do not require \(\eta\) to vary with \(H\).

For two rough primes use (3) with \(A_i=B_i=1,\ k_i=-1,\ d_1=p,\ d_2=q\). For one rough prime \(p\), \(j=sp-c\) with \(s=c-av\), and \(s\ne0\) by nonattainment or a strict right hit. A dyad \(p\asymp Q\) allows \(O(vQ/H)\) nonzero values of \(j\), each giving at most one \(p\). For a zero-prime hit \(v\gg H\) by rational separation and each admitted core costs \(O(1/H)\). Together with the discarded tail, this proves the first inequality of (1).

For three rough primes \(p<q<r\), if \(p\le H^{1/3}\), count its possible values and apply (3) to the new fixed core \(vp\) and the two remaining primes. Without summing the prescribed cores, the argument for (3) costs \(H^{-1+o(1)}\) individually and is uniform in all such polynomial-height cores. This gives \(H^{-2/3+o(1)}\).

It remains to take \(p>H^{1/3}\). If \(p>H\), the total change on removing the three primes is at most \(3/H\). A right hit remains right upon removal, and in the two-sided case \(R_v\ne x\). Consequently \(v\gg H\). Summing the three arbitrary reciprocal-prime weights contributes \(H^{o(1)}\), which gives \(H^{-1+o(1)}\) for the prescribed cores \(v\le H\). For \(H^{1/3}<p\le H\), \(0<|R_v-x|\le D/H+3/p\) again gives \(v\gg p\). Fix \(q,r\) and a dyad \(Q\le p<2Q\). On a hit, \(R_vR_qR_r\ge x/2\). The monotone function \(R_vR_qR_r(1-1/u)\) has derivative \(\gg_x Q^{-2}\) throughout this dyad. Hence the sum of \(1/(p-1)\) over possible \(p\) is \(O_x(Q^{-1}+Q/H)\). Multiply by \(1/\phi(v)\ll_x1/v\ll1/Q\), sum \(1/((q-1)(r-1))\ll_B(1+\log H)^2\) even using the harmonic bound over integers, then sum the \(p\)-dyads and the \(H^{o(1)}\) cores. The result is \(H^{-2/3+o(1)}\).

For the full-law statements set \(T=H^{1-\epsilon(H)}\). In the prefix through \(H^4\), the total number of selections exceeds \(10\lceil\log H\rceil\) with probability \(O(H^{-3})\), by the exponential Markov bound at moment \(e\) and \(\sum_{p\le H^4}1/p=O(\log\log H)\). Beyond \(H^4\) the expected total multiplicative loss is at most \(\sum_{p>H^4}p^{-2}\ll H^{-4}\), so it exceeds \(1/H\) with probability \(O(H^{-3})\). Off both errors, dropping all primes after \(T\) moves the ratio upward by at most \(10\lceil\log H\rceil/T+1/H\). The prefix is therefore still a hit with enlarged width \(1/H'\), where \(H'=H^{1-o(1)}\), and a strict right hit remains strict. Apply (1) to this prefix at \(H'\). The upper cutoff \(T\) is polynomial in \(H'\); the smooth cutoff still obeys \(P\le(\log H')^{1+o(1)}\).

## Primitive one-sided consequence and scope

Let \(\mathcal A_x\) be squarefree labels first crossing below \(x\) when their largest prime \(p\) is appended to a ratio strictly above \(x\). For each \(p\), the allowable prefix through the primes less than \(p\) is in the right window \(0<R_{m/p}-x\le x/(p-1)\). Appending \(p\) has probability \(1/p\). Dividing by \(V(p)\gg1/\log(2p)\) and using \(1/m\le1/\phi(m)\) gives, for \(J=2,3\),
\[
 \sum_{\substack{m\in\mathcal A_x,\ P^+(m)>X\\
 \#\{q\mid m:P(P^+(m))<q<P^+(m)\}\le J}}\frac1m
 \le X^{-e_J+o(1)},\qquad e_2=1,\ e_3=2/3,
\]
whenever \(2\le P(u)\le(\log u)^{1+o(1)}\). This follows by summing \(p^{-1-e_J+o(1)}\) over integers beyond \(X\). The ordinary-law result excludes a local mass exponent below one coming from the two-rough-prime sector at a nonattained rational. The comparison \(H^{-1+o(1)}\) allows a finite positive slope, and the unrestricted local mass and both one-sided derivative questions at \(3/4\) are open here.
