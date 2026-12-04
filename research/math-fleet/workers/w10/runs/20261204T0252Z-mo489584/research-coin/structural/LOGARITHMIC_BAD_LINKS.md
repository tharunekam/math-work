# A single logarithm for the size of every bad-partner set

Let \(E=T_q(u)\cap(Y,Y+X]\) consist of denominations at an allowed signed offset in the all-rank argument, with positive integer \(X\) and an integral endpoint \(Y\). It suffices that \(E\) contains no \(k=q+2\) disjoint nonempty equal-total subsets. The finite-cube argument and exclusion of a full progression of low-rank points give that hypothesis, including its pure-residue version. Put \(m=|E|\le X\).

Color every subset \(A\subseteq E\) by \((|A|,\sum_{a\in A}(a-Y))\). There are at most \((X+1)(X^2+1)\) colors. If one color contains a \(k\)-sunflower of distinct sets, deleting their common core produces \(k\) pairwise disjoint petals. All petals have the same cardinality, which is positive since the sets were distinct. They also have the same sum of translated labels and hence the same sum of original denominations. This contradicts the hypothesis.

For each fixed \(k\ge3\), Bucić, He and Lee prove that a \(k\)-sunflower-free family on \(m\) elements has size at most \(c_k^m\) with \(c_k<2\) when \(m\ge k-1\). Their result for all petal counts is an October 2026 preprint. Summing that bound over the color classes gives \((2/c_k)^m\le(X+1)(X^2+1)\), and so
\[
 \sup_{Y,u}|T_q(u)\cap(Y,Y+X]|=O_q(\log(2X)).
\]
The finitely many cases \(m<k-1\) can be included in the constant. Distinct powers of two show the logarithmic order is sharp for the abstract condition excluding equal-total blocks.

The all-rank word-count error consequently becomes \(O_H(X^{1-1/H}\log(2X))\). The stronger absolute error \(\sum_{n\le X}|r_H^{\rm ord}(n)-H!|\) obeys that same bound: use nonoptimal-word counts, lower-rank totals, repeated-coordinate tuples, and the finitely many larger-rank exceptions. For the scaled pure denominations the previously treated mixed optimal payments contribute the same lower-order count. In particular the positive real Laplace sum has additive error \(O_H(\log(2/t))\) around \((H!)^{1/H}t^{-1/H}\) as \(t\downarrow0\). No contradiction with a concentrated exceptional representation fiber follows from this rate alone.

Primary reference: Matija Bucić, Fankang He and Hyunwoo Lee, *Proof of the Erdős–Szemerédi sunflower conjecture*, arXiv:2610.26686, 19 October 2026, https://arxiv.org/abs/2610.26686. The needed qualitative exponential saving for every fixed \(k\ge3\) is stated in the authors' abstract. The earlier three-petal theorem alone only supplies the \(q=1\) case of this application. This note is a paper deduction using an external theorem. The pinned Lean finite-cube check covers the two finite propagation declarations only.
