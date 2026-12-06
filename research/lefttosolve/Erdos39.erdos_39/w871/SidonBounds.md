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

## Positive construction on logarithmically growing bands

The same finite construction supplies fully compatible blocks at the exact registered density on a band of consecutive scales. Fix an integer \(m\ge16\), set \(s=\lfloor\log_2 m\rfloor\), and choose a prime \(2^m<p<2^{m+1}\) by Bertrand's postulate. Use a single copy of the Erdős–Turán set above throughout the band

\[
2m-4s+6\le j\le 2m.
\]

Let \(B_j\) be its intersection with \([2^j,2^{j+1})\). Within and across the blocks, positive differences are distinct because all points belong to the same Sidon set and the blocks are disjoint. We claim that \(2^j\le |B_j|^2(j+2)^4\) at every indicated index.

Write \(L=2^j\). Every integer \(x\) with \(L\le2px\le2L-p\) gives \(L\le a_x<2L\). It satisfies \(0\le x<p\) since \(L\le2^{2m}<p^2\). The interval of possible \(x\) has length \(L/(2p)-1/2\) and contains at least \(L/(2p)-2\) integers. Thus

\[
|B_j|\ge 2^{j-m-2}-2\ge 2^{j-m-3}.
\]

The second inequality uses \(j\ge m+4\). This follows from \(m+2\ge4s\), since \(m\ge2^s\) and \(2^s+2\ge4s\) for integers \(s\ge4\). Finally \(2m-j+6\le4s\) gives

\[
2^{2m-j+6}\le 2^{4s}\le m^4\le(j+2)^4.
\]

Multiplying by \(2^{2j-2m-6}\) establishes the claim. The band has \(4\lfloor\log_2 m\rfloor-5\) consecutive indices. Passing from these finite moving bands to a single sequence covering every index still requires controlling differences shared by sets built with different primes. No nesting of the witnesses has been established.

## When consecutive bands can be separated by their diameters

Let \(k_j=\lceil 2^{j/2}/(j+2)^2\rceil\). Suppose all positive differences of block \(j\) exceed the diameter of block \(j-1\), and that both blocks meet the registered counts. Then

\[
\left({k_{j-1}\choose2}+1\right)(k_j-1)<2^j .
\]

The preceding block has \({k_{j-1}\choose2}\) distinct positive differences bounded by its diameter. Successive points of block \(j\) must therefore be at least \({k_{j-1}\choose2}+1\) apart in an interval of length \(2^j\). This bound concerns only a switch that orders all differences by size. Blocks from one common ruler may have interlaced difference sets.

The integer inequality first fails at \(j=81\). There \(k_{80}=163,520,469\) and \(k_{81}=225,714,075\), giving lower span \(3,017,677,949,289,396,997,359,278>2^{81}\). It fails at every later scale as well. For \(j\ge81\) both counts exceed 10, so \(k-1\ge0.9k\) for each count involved. Indeed the underlying threshold \(2^{s/2}/(s+2)^2\) is increasing for \(s\ge80\), since \(2(82/83)^4>1\). Bounding the left side by \(0.81k_{j-1}^2k_j/2\) from below and substituting the real cardinality thresholds shows its ratio to \(2^j\) is at least

\[
\frac{81\,2^{j/2}}{400(j+1)^4(j+2)^2}.
\]

The square of this bound exceeds one at \(j=81\), since \(6561\cdot2^{81}>160000\cdot82^8\cdot83^4\). Its ratio between successive squared bounds is at least \(2(82/83)^{12}>1\). Thus at every switch from scale \(j-1\) to \(j\ge81\), some positive difference in the new block must be at most the diameter of the preceding block.

## An obstruction to linear compression of two full parabola blocks

Let \(K\subset F\) be fields of odd characteristic \(p\), with \(|K|=p^n\). Take \(t\in F\setminus K\), an \(\mathbb F_p\)-linear map \(P:F\to W\), and graph points \((z,P(z^2))\) for \(z\) in each of \(K,t+K\). Suppose that ordered differences of distinct points are unique inside each block and disjoint between blocks. Then \(\dim_{\mathbb F_p}W\ge2n\).

Indeed, fix \(d\ne0\) in \(K\). Differences from \(z=x+d\) and \(x\), \(x\in K\), all have first coordinate \(d\). Their second coordinates \(P(2dx+d^2)\) exhaust \(P(K)\). Uniqueness implies that \(P\) is injective on \(K\). In the other block the same first coordinate gives the entire coset \(P(2td)+P(K)\). Thus \(P(2td)\notin P(K)\) for every \(d\in K\setminus\{0\}\). The linear map \(d\mapsto P(2td)+P(K)\) from \(K\) to \(W/P(K)\) has zero kernel. Both \(P(K)\) and the quotient therefore have dimension at least \(n\).

There is a quantitative version for incomplete blocks \(A\subset K\) and \(t+B\), \(B\subset K\). Put \(Q=|K|\), \(a=|A|\), \(b=|B|\), \(M=|P(K)|\), and \(D=\{d\in K:P(2td)\in P(K)\}\). Under the same uniqueness and disjointness assumptions,

\[
|D|\left(\frac{a^2+b^2}{Q}-M\right)\le a+b-M .
\]

For each \(d\in D\setminus\{0\}\), all pairs with first difference \(d\) land in the same set of \(M\) possible second differences, counted across both blocks. Summing over these \(d\) gives an upper bound \((|D|-1)M\). Including \(d=0\), the counts before projection instead equal \(\sum_C (|A\cap C|^2+|B\cap C|^2)\), over the \(Q/|D|\) cosets of \(D\) in \(K\). Cauchy–Schwarz bounds this below by \((a^2+b^2)|D|/Q\). Remove the \(a+b\) diagonal pairs and rearrange. For example, if \(M=Q\) and \(a/Q=b/Q=\alpha>1/\sqrt2\), then \(|D|\le(2\alpha-1)/(2\alpha^2-1)\); the image of \(K\) in \(W/P(K)\) has size \(Q/|D|\). The bound permits substantially sparser blocks, including the inverse-polynomial losses allowed by the registered target.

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
