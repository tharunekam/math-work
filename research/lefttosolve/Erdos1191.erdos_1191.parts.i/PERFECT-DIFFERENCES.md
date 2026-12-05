# Positive differences and Erdős 1191(i)

Write \(A(x)=|A\cap[1,\lfloor x\rfloor]|\) and \(s(x)=\sqrt{x/\log x}\) for \(x>1\). A perfect difference set in the positive integers represents every positive integer exactly once as an ordered positive difference. Such a set is Sidon.

## Reduction to perfect difference sets

Cilleruelo and Nathanson, *Perfect difference sets constructed from Sidon sets*, Theorem 1.1, show that for **every** Sidon set \(B\) of positive integers and **every** function \(\omega(x)\to\infty\), there is a perfect difference set \(P\subseteq\mathbb N\) with \(P(x)\ge B(x/3)-\omega(x)\). The construction dilates by three, deletes a thin subset and inserts sparse pairs. [Published paper, Theorem 1.1](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/combinatorica.pdf) · [arXiv](https://arxiv.org/abs/math/0609244)

In the Lean statement the underlying type is the naturals including zero. For a Sidon set \(A\) there, take \(B=A\setminus\{0\}\). It is Sidon by restriction, and the intersection with \([1,x]\) used in the statement gives exactly \(B(x)=A(x)\). Interpret \(P\) as a subset of the same Lean type supported on positive integers.

Choose \(\omega(x)=\log(x+2)\), so \(\omega(x)/s(x)\to0\). For integers \(n\to\infty\), put \(m=\lfloor n/3\rfloor\). Then \(m/n\to1/3\), \(\log m/\log n\to1\), and consequently \(s(m)/s(n)\to1/\sqrt3\). If \(0<c<\liminf B(n)/s(n)\), then \(B(m)\ge c s(m)\) eventually, and hence
\[
\liminf_{n\to\infty}\frac{P(n)}{s(n)}
\ \ge\ \frac{c}{\sqrt3}.
\]
Taking the supremum over such \(c\) gives the factor \(1/\sqrt3\), including an infinite liminf by testing arbitrarily large finite \(c\). The zero case follows from nonnegativity. The normalized counts are nonnegative eventually, so applying this argument to finite thresholds gives the same implication for the registered extended-nonnegative-real liminf. Conversely, every perfect difference set qualifies as an infinite Sidon set. Thus the zero-liminf question for all infinite Sidon sets is equivalent to its restriction to perfect difference sets. This uses Theorem 1.1 as a published mathematical input.

## An obstruction to amplification by finitely many affine copies

Take \(k\ge2\) complete copies \(M p_i A+r_i\) in distinct residues modulo \(M\), with integer slopes \(p_i\ge1\). Suppose the residues form a Sidon set in \(\mathbb Z/M\mathbb Z\) so that each unordered tag pair can be identified from its sum. Write \(\Delta^+A=\{a-b:a,b\in A,\ a>b\}\). If the union is Sidon, the sets \(p_i\Delta^+A\) are pairwise disjoint: a shared positive difference would be represented by two distinct ordered endpoint pairs in the union. In particular the slopes must be distinct. For perfect \(A\), any two such sets share \(\operatorname{lcm}(p_i,p_j)\), so even two complete copies cannot be joined by this construction.

There are \(k(k-1)\) distinct nonzero ordered tag differences, so \(M\ge k(k-1)+1\). For \(c=\liminf A(n)/s(n)>0\), the lower bounds for the individual copies give critical coefficient \(cF\) where
\[
 F=\frac{1}{\sqrt M}\sum_i\frac{1}{\sqrt{p_i}}<1.
\]
Indeed at most one slope is one, so the numerator is at most \(1+(k-1)/\sqrt2\), and
\[
 k(k-1)+1-\left(1+\frac{k-1}{\sqrt2}\right)^2
  =(k-1)\left(\frac{k+1}{2}-\sqrt2\right)>0 .
\]
For a regularly varying profile \(A(n)\sim c s(n)\) this is the exact coefficient of the disjoint union. Under just the positive-liminf assumption, fluctuations at the different dilated scales could raise the liminf of the sum above the sum of its individual lower bounds. The numerical obstruction limits this particular guarantee. The perfect-set obstruction above concerns the Sidon property itself and does not require a regularity assumption.
