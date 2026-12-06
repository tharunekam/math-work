# A window bound for the dyadic Sidon blocks in Erdős 39

The registered hypothesis asks for finite Sidon sets \(B_j\) in the integer intervals \([2^j,2^{j+1})\). Their positive differences must be distinct within each block and disjoint across all blocks. It requires \(|B_j|\ge 2^{j/2}/(j+2)^2\) at every scale. The weighted difference count below gives a necessary condition on every finite family and its residue counts. [Registered hypothesis](https://lefttosolve.com/p/Erdos39.erdos_39.R2.H1.R1.H1)

## An integer bound at each length and modulus

Take a finite family of such blocks. The argument allows any supporting intervals of integer lengths \(L_j\). Translate each separately to start at zero. Fix a progression step \(q\ge1\) and a window of \(h\ge1\) consecutive grid sites. For each residue \(r\) occurring in interval \(j\), write \(M_{jr}\) for the number of interval sites in that class and \(k_{jr}\) for the number occupied. Set

\[
T_{jr}=M_{jr}+h-1,\qquad
h k_{jr}=T_{jr}u_{jr}+v_{jr},\qquad 0\le v_{jr}<T_{jr}.
\]

Then

\[
\boxed{\quad
\sum_{j,r}\left(T_{jr}{u_{jr}\choose2}+u_{jr}v_{jr}\right)
\ \le\ {h\choose2}.
\quad}
\]

To prove this, use grid coordinates \(0,\ldots,M_{jr}-1\) in each residue class. There are \(T_{jr}\) windows with left endpoints \(1-h,\ldots,M_{jr}-1\). Write \(c_s\) for the number of occupied sites in one such window. Each site occurs in \(h\) windows, so \(\sum_s c_s=h k_{jr}\). For integer entries with this sum, \(\sum_s {c_s\choose2}\) is minimized when all entries differ by at most one. Indeed moving one point from an entry \(a\) to one \(b\le a-2\) reduces the sum by \(a-b-1>0\). The minimum over all integer occupancy vectors with this sum is \(T_{jr}{u_{jr}\choose2}+u_{jr}v_{jr}\).

An increasing pair of grid sites at distance \(d<h\) lies together in exactly \(h-d\) windows. Its difference as a pair of original integers is \(qd\). Sidonicity within blocks and disjointness across blocks permit at most one such pair, over the entire family, for each \(d\). Consequently the total number of pairs counted with their window multiplicities is at most \(\sum_{d=1}^{h-1}(h-d)={h\choose2}\). This proves the bound.

For \(q>1\) the calculation detects concentration in residue classes from their occupancy counts alone. Translations of entire blocks preserve the bound.

## A finite profile that fails

Take eight blocks with \(j=13,\ldots,20\) and proposed minimum counts \(\lfloor\sqrt{2^j}/2\rfloor\). These are \(45,64,90,128,181,256,362,512\). They need 260,226 distinct differences, fewer than the 1,048,575 positive differences below the longest block length. For \(q=1\) and \(h=2048\), the window bound instead requires

\[
2,367,587\le {2048\choose2}=2,096,128.
\]

This fails. The integer lower bound is nondecreasing in each proposed count, so allowing larger block sizes also fails for this profile.

Each block in this example is individually realizable. Use respectively the odd primes \(47,67,97,131,181,257,367,521\). For each row the relevant prime \(p\) is at least the proposed count and satisfies \(2p^2\le 2^j\). The Erdős–Turán construction takes \(a_x=2px+(x^2\bmod p)\) for \(0\le x<p\), all in \([0,2p^2)\). If \(a_x-a_y=a_u-a_v>0\), then \(x-y=u-v\), because subtracting the low-digit differences has absolute value less than \(2p\). Reduction modulo \(p\) gives \((x-y)(x+y)=(u-v)(u+v)\). The common nonzero difference is invertible in \(\mathbb F_p\), so \(x+y=u+v\bmod p\). Since \(p\) is odd we obtain \(x=u\) and \(y=v\). Any subset of the required size can be translated into its own dyadic interval. The obstruction therefore comes from compatibility across the eight blocks. [Erdős and Turán, *On a problem of Sidon in additive number theory*](https://combinatorica.hu/~p_erdos/1941-01.pdf)

## A necessary loss over a moving range of scales

Write \(k_j=|B_j|\) and take \(q=1\). Cauchy–Schwarz gives \(\sum_s c_s^2\ge (h k_j)^2/(L_j+h-1)\) for each block. Since \(\sum_s c_s=h k_j\), the same upper bound on pairs implies, for any finite set \(I\) of indices,

\[
\sum_{j\in I}\frac{k_j^2}{L_j+h-1}\le 1-\frac1h+\frac1h\sum_{j\in I}k_j.
\]

Let \(L_j=2^j\), \(h=2^t\), \(c=\lfloor\sqrt t\rfloor\), and \(I=\{t+c,\ldots,2t-c\}\). In this range \(L_j+h-1\le(1+2^{-c})L_j\). The individual Sidon bound \({k_j\choose 2}\le L_j-1\) gives \(k_j\le1+\sqrt{2L_j}\). Summing the geometric progression of \(2^{j/2}\) from its largest term backwards shows \(\sum_{j\in I} k_j/h=O(t2^{-t}+2^{-c/2})\). It follows that

\[
\limsup_{t\to\infty}\;
\sum_{j=t+\lfloor\sqrt t\rfloor}^{2t-\lfloor\sqrt t\rfloor}
\frac{k_j^2}{2^j}\ \le 1.
\]

For example, a family with \(k_j\ge 2^{j/2}/(C\sqrt j)\) for all sufficiently large \(j\) requires \(C\ge\sqrt{\log 2}\), since the harmonic sum on this interval tends to \(\log 2\) (natural logarithm). The denominator \((j+2)^2\) in the registered target leaves room in this inequality. The unresolved task is to construct the disjoint difference sets with that loss.

## Verification and relation to earlier work

The accompanying program reproduces the integer certificate above. It also exhaustively checks every disjoint-difference family in intervals of lengths 4, 5, and 6, for \(q=1,2,3\) and \(h=1,\ldots,6\). Across 71,892 family/modulus/window choices, independently counted window pairs equal the weighted difference sum and both inequalities hold.

Counting small differences with weights is a classical method for bounding the lower density of an infinite Sidon sequence. The finite residue-class certificate specializes that method to the registered packing hypothesis. Cilleruelo's published infinite construction attains exponent \(\sqrt2-1+o(1)\). This note gives a proof on paper and a finite arithmetic replay. The full Erdős conjecture and its registered dyadic hypothesis remain open. [Survey of weighted short differences](https://doi.org/10.1112/jlms.70702) · [Cilleruelo's construction](https://arxiv.org/abs/1209.0326)
