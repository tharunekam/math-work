# Reflection averaging bounds every logarithmically capped subset of the digit cube

Let \(X\subseteq\{0,1\}^m\), with coordinatewise addition in
\(\mathbb Z^m\). Suppose each sum has at most \(K\) ordered
representations from \(X\). Then the following integer inequality holds
for every \(m\ge0\).

\[
3^m|X|^2\le 8^m K
\qquad\text{if \(X\ne\varnothing\).}
\]

The inequality also holds for empty \(X\) and nonnegative \(K\).
It uses the multiplicities of the full cube's sum rows as well as
their support.

## An inequality for four finite sets

For finite \(A,B,C,D\subset\mathbb Z^m\), let
\(\Lambda(A,B,C,D)\) count the tuples \(a+b=c+d\) in
\(A\times B\times C\times D\). Write \(E(A)=\Lambda(A,A,A,A)\).
If \(E(A)=E(B)=E(C)=E(D)=e\), then \(\Lambda(A,B,C,D)\le e\).

Indeed, for each vector \(t\), let \(d_A(t)\) count ordered pairs in
\(A^2\) with difference \(t\). The identity
\(a+b=a'+b'\iff a-a'=b'-b\) gives
\(\Lambda(A,B,A,B)=\sum_t d_A(t)d_B(t)\). Cauchy–Schwarz bounds
this by \(\sqrt{E(A)E(B)}\), since \(\sum_t d_A(t)^2=E(A)\).
Applying Cauchy–Schwarz to the sum multiplicities of \(A+B\) and
\(C+D\) gives

\[
\Lambda(A,B,C,D)^2\le
\Lambda(A,B,A,B)\,\Lambda(C,D,C,D)\le e^2 .
\]

## Averaging over all coordinate reflections

For each \(m\)-bit mask \(s\), let \(X_s\) be the image of \(X\)
under the map replacing \(x_i\) by \(1-x_i\) at the marked positions.
Each reflection sends a sum digit \(t_i\) to \(2-t_i\) there and
leaves all other sum digits in place. Thus \(E(X_s)=E(X)\).
Every cube word belongs to exactly \(|X|\) reflected images. For each \(x\in X\) there is a unique mask sending \(x\) to
the word.

Count \(\Lambda(X_s,X_t,X_u,X_v)\) over all four masks. Each additive
quadruple in the full cube contributes \(|X|^4\) choices of masks.
In one coordinate the three possible sums have multiplicities
\(1,2,1\), giving \(1^2+2^2+1^2=6\) additive quadruples. The full
cube therefore has \(6^m\) quadruples. The four-set inequality bounds
each term in the mask sum by \(E(X)\), yielding

\[
6^m|X|^4\le 16^m E(X).
\]

Finally \(E(X)=\sum_z r_X(z)^2\le K\sum_zr_X(z)=K|X|^2\).
Cancellation for nonempty \(X\) proves the inequality.

## Consequence for the integer construction

Let \(U\) have base-four digits 0 and 1, let \(E=\{4^j:j\ge0\}\),
and set \(S=U\cup(2U+E)\). Put
\(\gamma=\tfrac12\log_4(8/3)=0.353759\ldots\).
For any \(A\) satisfying \(r_A(n)=O(\log(n+2))\) on all rows,

\[
|(A\cap S)\cap[0,N)|=O\bigl(N^\gamma(\log N)^{3/2}\bigr).
\]

For \(m=\lceil\log_4 N\rceil\), the retained words of \(U\) below \(N\)
give \(m\)-bit vectors. Their coordinatewise sums have digits at most 2,
so they are distinguished as ordinary integer sums. The cap on rows
below \(2N\) gives \(K=O(\log N)\) and the retained count is
\(O(N^\gamma\sqrt{\log N})\). For the \(j\)-th shifted layer, take the
vectors of the \(u\) for which \(2u+4^j\in A\cap[0,N)\). A sum
vector representing \(w\) contributes its ordered pairs to the
integer row \(2w+2\cdot4^j<2N\). The same bound holds for that layer.
There are at most \(m\) possible shifts. Adding the point 2 to
\(S\) changes the overlap by at most one.

By the [population lower bound](base-four-thinning-obstruction.md),
a nonzero ordinary logarithmic limit forces \(A(N)=\Omega(\sqrt{N\log N})\).
Its overlap proportion with \(S\) is consequently
\(O(N^{-(1/2-\gamma)}\log N)\).
