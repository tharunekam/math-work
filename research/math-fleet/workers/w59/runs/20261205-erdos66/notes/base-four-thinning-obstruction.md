# How much of the base-four set can a logarithmic witness retain?

Write \(r_A(n)\) for the number of ordered pairs from \(A\subseteq\mathbb N_0\)
with sum \(n\), and \(A(N)=|A\cap[0,N)|\). Let \(S=U\cup B\), where \(U\)
has base-four digits in \(\{0,1\}\), \(E=\{4^j:j\ge0\}\), and \(B=2U+E\).
With \(\alpha=\log_4 3\), every set \(A\) satisfying
\(r_A(n)=O(\log(n+2))\) has

\[
|(A\cap S)\cap[0,N)|=O\bigl(N^{\alpha/2}(\log N)^{3/2}\bigr).
\]

For either \(T=U\) or \(T=B\), let \(q=|(A\cap T)\cap[0,N)|\). Its \(q^2\)
ordered pairs have sums in \((T+T)\cap[0,2N)\). Each such row contains
at most \(O(\log N)\) pairs from \(A\), including the finitely many initial
rows after enlarging the constant. Hence

\[
q^2\ \le\ O(\log N)\,|(T+T)\cap[0,2N)|.
\]

Take \(m=\lceil\log_4(2N)\rceil\). Every element of \(U+U\) below \(2N\)
is an \(m\)-digit word over \(\{0,1,2\}\), giving at most \(3^m\) rows.
Every element of \(B+B\) below \(2N\) is \(2w+4^i+4^j\), where \(w\)
is such a word and \(i,j<m\), giving at most \(m^2 3^m\) rows for \(N\ge2\).
Since \(3^m=O(N^\alpha)\), taking square roots and adding the two bounds
proves the claim. Adjoining the point 2 to \(S\) increases the overlap
bound by at most one.

## Consequence of the registered ordinary limit

If \(r_A(n)/\log n\to L\ne0\), nonnegativity for \(n\ge2\) implies \(L>0\).
For sufficiently large \(n\), \((L/2)\log n\le r_A(n)\le 2L\log n\).
All ordered pairs counted on \(\lceil N/2\rceil\le n<N\) have both
summands below \(N\). Therefore, for large \(N\),

\[
A(N)^2\ \ge\sum_{\lceil N/2\rceil\le n<N}r_A(n)
\ \ge\ \lfloor N/2\rfloor\,(L/2)\log(N/2).
\]

In particular \(A(N)=\Omega(\sqrt{N\log N})\), and

\[
\frac{|(A\cap S)\cap[0,N)|}{A(N)}
=O\bigl(N^{-(1-\alpha)/2}\log N\bigr)\longrightarrow0 .
\]

Every genuine witness must consequently obtain a proportion tending to
one of its points from outside \(S\). This excludes all subsets of \(S\)
and all replacements retaining a positive proportion of the witness
along arbitrarily large cutoffs.

## The square-block analogue

The earlier square-block construction proves an upper bound
\(\sqrt N\,2^{O(\sqrt{\log N})}\) for the self-sum supports of its two
constituents below \(N\). Its proof counts the two digit-factor self-sum
supports and their translates by pairs of compatible shifts. The shifts
contribute only a polynomial factor in \(\log N\), absorbed in the
displayed estimate. Applying the same \(q^2\) inequality to each
constituent gives overlap at most \(N^{1/4}2^{O(\sqrt{\log N})}\).
The required hypothesis here is the explicit cover of *all* constituent
self-sums. A bound for rows failing a target formula alone can omit some
self-sums and would not justify the argument. The square-block case is
also recorded in the earlier [construction](../sparse-exceptions.md).
