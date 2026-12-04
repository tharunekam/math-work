# Growing split-prime masks with a shrinking larger-side distance coefficient

## Result for every prescribed size

Fix \(1/2<c<1\) and let
\[
 a(c)=c\log(2c)-c+\tfrac12>0,\qquad b(c)=1-c+c\log c>0.
\]
For each sufficiently large integer \(n\), choose any real \(y=y(n)\to\infty\) with \(y\le\sqrt{\log\log n}\). Let \(\mathcal P=\{p\le y:p\equiv1\bmod4\}\) and \(M=\prod_{p\in\mathcal P}p\). There are disjoint sets \(A,B\subset\mathbf Z[i]\), with \(n=|A|\) exactly and \(m=|B|\), whose complete cross-distance cardinality \(k\) satisfies
\[
 m\sim n/M^2,\qquad
 k\sim \frac{4K}{\pi}\frac{n}{\sqrt{\log n}}\,T_y,\qquad
 T_y=(\log y)^{-a(c)+o(1)}. \tag{1}
\]
Here \(K\) is the Landau–Ramanujan constant, and \(T_y\) is the explicit independent-Bernoulli tail defined in section 2. All logarithms are natural.

For the explicit choice \(y=\sqrt{\log\log n}\) the imbalance is \(\exp((1+o(1))\sqrt{\log\log n})\). More generally, given **any** prescribed function \(h(n)\to\infty\), set
\[
 y(n)=\min\{\sqrt{\log\log n},\tfrac12\log h(n)\}.
\]
Then \(n/m\to\infty\) and \(n/m\le h(n)\) for all sufficiently large \(n\), while the coefficient in (1) still tends to zero. This quantifies a near-balanced two-color construction at every larger-side size. The precise comparisons for its smaller side and its geometric-mean scale are given in section 5.

## 1. Split divisibility and its two distributions

For positive integers \(s\), define
\[
 H_y(s)=\#\{p\in\mathcal P:p\mid s\},\qquad L=\log\log y,\qquad t=\lceil cL\rceil .
\]
At a uniformly chosen residue \(z\in\mathbf Z[i]/p\mathbf Z[i]\), the condition \(p\mid N(z)\) is the union of the two coordinate axes under the splitting into \(\mathbf F_p\times\mathbf F_p\). Its probability is \(\rho_p=2/p-1/p^2\). Across the chosen primes these events are independent by the Chinese remainder theorem. The prime number theorem in the progression, with its standard fixed-modulus remainder and partial summation, gives
\[
 \sum_{p\in\mathcal P}\frac1p=\tfrac12\log\log y+O(1),
 \qquad \log M=(\tfrac12+o(1))y.
\]
Consequently a typical vector residue has about \(L\) selected prime divisors in its norm. More precisely the fraction of residues with fewer than \(t\) is \(O_c((\log y)^{-b(c)})\). For \(z=c<1\), the exponential Markov bound for the lower tail is
\[
 c^{-t}\prod_{p\in\mathcal P}(1+(c-1)\rho_p).
\]
Its logarithm is at most \(-b(c)L+O_c(1)\), by the reciprocal-prime estimate and convergence of \(\sum_p p^{-2}\). Rounding the threshold changes only the constant.

A uniformly sampled **represented integer**, in contrast, has split divisibility probabilities \(1/p\) at these primes. Section 2 verifies the required joint approximation as the cutoff grows. This difference between vector and integer sampling makes the palette smaller while leaving the rich vector mask dense.

## 2. The uniform represented-integer tail

Let \(\mathcal S\) be the positive integers representable as two squares, and let \(S(X)=|\mathcal S\cap[1,X]|\). Landau's expansion gives
\[
 S(X)=KX/\sqrt{\log X}\,[1+O(1/\log X)].
\]
For \(d\mid M\), division of a represented multiple of \(d\) by \(d\) preserves representability, since every factor of \(d\) splits in the Gaussian integers. Multiplication by \(d\) also preserves it. Therefore the number of represented \(s\le X\) divisible by \(d\) is exactly \(S(X/d)\).

Uniformly for \(X\asymp n\) and \(d\mid M\),
\[
 \frac{S(X/d)}{S(X)}
 =\frac1d\left[1+O\!\left(\frac{1+\log M}{\log X}\right)\right].
\]
The choice of \(y\) makes \(\log M=O(\sqrt{\log\log n})\). Apply inclusion-exclusion to every exact divisor pattern \(J\subseteq\mathcal P\). The main terms are exactly the joint probabilities of independent Bernoulli variables \(I_p\) of means \(1/p\). Summing absolute errors over all \(J\) costs at most
\[
 O\!\left(\frac{1+\log M}{\log X}\right)\!
 \sum_{d\mid M}\frac{2^{\omega(d)}}d
 =O\!\left(\frac{(1+\log M)\log y}{\log X}\right). \tag{2}
\]
In the sum each divisor can occur for any subset of its own prime factors. The Euler product \(\prod_{p\in\mathcal P}(1+2/p)\ll\log y\) gives the last bound. This controls the error of every event of divisor patterns, including the rich tail.

Define \(T_y=\Pr(\sum I_p\ge t)\). For fixed \(z>0\) in a compact neighborhood of \(2c\),
\[
 G(z)=\mathbf E z^{\sum I_p}=\prod_{p\in\mathcal P}(1+(z-1)/p),
 \qquad \log G(z)=\tfrac12(z-1)L+O_c(1).
\]
Putting \(z=2c>1\) gives \(T_y\ll_c\exp(-a(c)L)\). For the matching logarithmic lower bound, tilt the distribution by \(z^{\sum I_p}/G(z)\) with \(z=2c+L^{-1/4}\). Under the tilt the independent success probabilities are \(z/(p+z-1)\), hence the mean is \(cL+\tfrac12L^{3/4}+O_c(1)\) and the variance is \(O_c(L)\). With probability tending to one the tilted sum lies between \(t\) and \(cL+L^{3/4}\). Undoing the tilt on this event gives
\[
 T_y\ge (1-o(1))G(z)z^{-(cL+L^{3/4})}
      =\exp(-a(c)L+o(L)).
\]
Thus the tail stated in (1) holds. Error (2) is \(o(T_y)\) uniformly in all \(y\) under consideration. In particular
\[
 |\{s\le X:s\in\mathcal S,\ H_y(s)\ge t\}|
   =(1+o(1))S(X)T_y \qquad (X\asymp n). \tag{3}
\]

## 3. Exact construction of both colors

Write \(r=\sqrt{n/\pi}\), \(\eta=(\log y)^{-b(c)/2}\), and \(R_\pm=(1\pm\eta)r\). The smaller color is
\[
 B=\{z\in M\mathbf Z[i]:|z|\le R_-\}.
\]
Its size is \(\pi R_-^2/M^2+O(R_-/M+1)\), hence \(m\sim n/M^2\).

Call a point \(z\in\mathbf Z[i]\) admissible if \(z\notin M\mathbf Z[i]\) and \(H_y(Nz)\ge t\). Begin \(A\) with all admissible points in the disk of radius \(R_-\), and fill from the admissible annulus of outer radius \(R_+\) until its size is exactly \(n\). One may order the annular points lexicographically to make the choice deterministic.

The inner disk has fewer than \(n\) lattice points in total for all large \(n\), by its area and an \(O(R_-+1)\) boundary error. For any chosen set of residue classes modulo \(M\), the disk count equals its area times the residue density with absolute error \(O(MR_++M^2)\): count separately in each grid of spacing \(M\), with boundary error \(O(R_+/M+1)\) per class. Section 1 therefore bounds the inadmissible fraction in the larger disk by
\[
 O_c((\log y)^{-b(c)})+M^{-2}+O(M/R_++M^2/R_+^2)=o(\eta).
\]
Since \(\pi R_+^2=n(1+\eta)^2\), the annulus supplies enough points. The two colors are disjoint by construction.

## 4. Realization of the complete palette

For every \(a\in A,b\in B\) and \(p\in\mathcal P\), the congruence \(a-b\equiv a\bmod p\mathbf Z[i]\) gives
\[
  p\mid N(a-b)\quad\Longleftrightarrow\quad p\mid N(a).
\]
Hence every cross squared distance is a rich represented integer. Its size is at most \((R_-+R_+)^2\).

Conversely, take a rich represented \(s\le(2R_- -\sqrt2 M)^2\). Select a Gaussian vector \(v\) of norm \(s\) such that no rational split prime \(p\in\mathcal P\) divides \(v\) as a Gaussian integer. This is always possible by allocating the entire exponent at \(p\) to one of its conjugate factors in the representation of \(s\). Thus \(v\notin M\mathbf Z[i]\) for all large \(n\), when \(\mathcal P\) is nonempty. Choose \(b\in M\mathbf Z[i]\) nearest to \(-v/2\). The error is at most \(M/\sqrt2\), so \(b\) and \(a=b+v\) both lie in the inner disk. The point \(a\) is outside \(M\mathbf Z[i]\), and its norm has the same selected divisibility pattern as \(s\). Consequently \(a\in A,\ b\in B\), realizing \(s\) as an actual cross squared distance.

The complete palette is therefore squeezed between the two rich represented-integer counts in (3) at \(X=(2R_- -\sqrt2 M)^2\) and \(X=(R_-+R_+)^2\). Both are asymptotic to \(4n/\pi\). Their Landau main terms have ratio tending to one, which proves the asymptotic with \(T_y\) in (1). The rigid cluster of pins preserves all selected divisibilities simultaneously. This argument uses their actual positions and gives both inclusions for the complete palette.

## 5. Comparisons and the balance gap

From \(\log M\sim y/2\), one has \(M\to\infty\), \(M^2=(\log n)^{o(1)}\), and \(\log m\sim\log n\). Equation (1) gives the following actual comparisons.

| Reference quantity | Asymptotic behavior of the palette divided by it |
|---|---|
| \(n/\sqrt{\log n}\) | \((4K/\pi+o(1))T_y\to0\) |
| \(m\) | \(O(M^2T_y/\sqrt{\log n})\to0\) |
| \(\sqrt{mn}\) | \(O(MT_y/\sqrt{\log n})\to0\) |
| \(m/\sqrt{\log m}\) | \((4K/\pi+o(1))M^2T_y\to\infty\) |
| \(\sqrt{mn}/\sqrt{\log n}\) | \((4K/\pi+o(1))MT_y\to\infty\) |

The last two limits follow from \(T_y=(\log y)^{-a(c)+o(1)}\), whereas \(M=\exp((1/2+o(1))y)\). They establish the cost of the unequal sizes for this construction. The full masks provide a coefficient shrinking on the larger-side scale and an arbitrarily slowly diverging imbalance. The balanced little-o assertion requires a different mechanism. Arbitrary trimming of the larger color can remove distances, so the displayed lower comparisons attach to the specified construction, including its prescribed annular filling.

For the general \(h(n)\) choice, \(y\le\tfrac12\log h(n)\) and \(\log M^2=(1+o(1))y\) yield \(n/m\sim M^2\le h(n)\) eventually. All estimates above apply for this explicit schedule without a nonquantitative diagonal extraction.

Primary references for the analytic inputs are O. Gorodetsky, *Sums of two squares are strongly biased towards quadratic residues*, §1A, https://arxiv.org/pdf/2111.12662 , which records Landau's expansion with its first-order remainder, and M. A. Bennett, G. Martin, K. O'Bryant and A. Rechnitzer, *Explicit bounds for primes in arithmetic progressions*, Theorem 1.1 and companion estimates, https://personal.math.ubc.ca/~bennett/BeMaObRe-IJM-2018.pdf . The probability transfer (2) uses divisibility by split primes and the ordinary one-variable Landau estimate.

Independent review: pr_audit checked the changing-modulus error sum, tilting exponent, one-sided Gaussian allocation, annular cardinality control, and the normalized comparisons. That agent independently obtained the same clustered construction by a diagonal argument. This note is an ordinary mathematical proof.
