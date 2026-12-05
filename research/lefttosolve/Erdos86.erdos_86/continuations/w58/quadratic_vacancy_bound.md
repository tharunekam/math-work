# Sharp vacancy at half density for quadratic rows

For a square-free edge subgraph of \(Q_n\), let \(p_i\) be the
density of direction \(i\), \(p=n^{-1}\sum_i p_i\), and \(v_{ij}\)
the empty-square proportion for directions \(i,j\). Write
\(v=\binom n2^{-1}\sum_{i<j}v_{ij}\).

**Theorem.** If all directional indicators have Boolean multilinear
degree at most two and \(p\to1/2\) as \(n\to\infty\), then
\(\limsup v\le1/8\). The construction in
*balanced_quadratic_vacancy.md* attains \(1/8\) with \(p_i=1/2\)
in every direction. If the rows instead have uniformly bounded
numbers of distinct transverse unit translates and \(p\to1/2\),
then \(v\to0\).

## A finite identity for two rows

Let \(f_i\in\{0,1\}\) denote presence, \(s_i=(-1)^{f_i}\), and
\(R_j\) a vertex translation by the \(j\)-th unit vector.
Write \(B=f_i+R_j f_i\) and \(D=f_j+R_i f_j\) in \(\mathbb F_2\).
Both derivatives omit coordinates \(i,j\). On \(B=D=0\), both
pairs of parallel edges are constant. Square-freeness rules out
two present pairs. The quantity \(s_i+s_j\) on this event is
two for an empty square and zero otherwise. On \(B=1\),
\(s_i\) cancels when averaged over bit \(j\), even after specifying
\(D=0\). The analogous cancellation holds for \(s_j\). Thus
\[
 \begin{aligned}
 2v_{ij}
 &=\mathbb E[(s_i+s_j)\mathbf1_{\{B=D=0\}}]\\
 &=\mathbb E[s_i\mathbf1_{\{D=0\}}]
   +\mathbb E[s_j\mathbf1_{\{B=0\}}],\\
 4v_{ij}
 &=1-2p_i+1-2p_j
   +\mathbb E[s_i(-1)^D]+\mathbb E[s_j(-1)^B].
 \tag{1}
 \end{aligned}
\]
Uniform vertex sampling gives the same proportion as sampling the
geometric \(i,j\)-faces, since each face has four possible roots.

## Vanishing vacancy among rows with few translates

Consider a sequence of axis sets \(I\) with \(|I|\to\infty\).
Assume that every row in \(I\) has at most \(L\) distinct transverse
unit translates and \(\max_{i\in I}|p_i-1/2|\to0\). Rows outside
\(I\) are arbitrary. Then the average of \(v_{ij}\) over pairs
inside \(I\) tends to zero.

Suppose otherwise. For some fixed \(\delta>0\) a positive fraction
of the pairs have \(v_{ij}\ge\delta\). Split \(I\) into two parts
so that a positive density of these pairs crosses the split. Such
a split exists by assigning independent fair labels. In each row
give its translate classes arbitrary labels \(1,\ldots,L\). Color
a crossing pair by the class of the right axis in its left row and
the class of the left axis in its right row. At least one of the
\(L^2\) colors contains a positive density of the high-vacancy
pairs. The inherited positive densities here can all be bounded
independently of \(|I|\).

For any prescribed \(M\), this color contains a complete
\(M\)-by-\(M\) bipartite graph once \(|I|\) is sufficiently large.
Indeed a positive fraction of the right vertices have a positive
fraction of the left vertices as neighbors. A uniformly chosen
\(M\)-subset of the left part is contained in a positive fraction
of those neighborhoods in expectation, since \(M\) is fixed.
Some choice has at least \(M\) common neighbors. Denote the two
selected blocks by \(X,Y\). Each of their \(M^2\) cross pairs
still has unconditional vacancy at least \(\delta\).

Freeze every other coordinate to a uniformly chosen outside
assignment \(z\). In any \(X\)-row all \(Y\)-unit translates agree
on the restricted cube. Therefore every flip of two \(Y\)-bits
fixes the row, and its dependence on \(Y\) is through parity only.
Interchange \(X,Y\) for the other rows. For \(i\in X,j\in Y\), the
event that both parallel \(i\)-edges are present depends only on
\(X\), since the two evaluations sample both \(Y\)-parities. The
event that both \(j\)-edges are present depends only on \(Y\).
If both events were nonempty, combining their two assignments would
give a square. Hence at least one row has zero probability of a
parallel present pair on that slice. In that row the probability
of a parallel absent pair is \(1-2p_i^z\) or \(1-2p_j^z\), by
inclusion-exclusion. In particular
\[
 v_{ij}^z\le2(1/2-p_i^z)_++2(1/2-p_j^z)_+ .
\]

For fixed \(\tau>0\), the finite ordered matching bound in
*ordered_rows.md* supplies a dimension-independent
\(K=K(L,\tau)\) on the number of rows of density greater than
\(1/2+\tau\) with at most \(L\) unit translates. Restriction to
the slice preserves the bound on the number of translates. Thus the
mean positive excess of its \(2M\) selected rows is at most
\(\tau+K/(4M)\). For
\(\eta=\max_{i\in I}|p_i-1/2|\), the expected mean negative excess
is at most \(\tau+K/(4M)+\eta\), since
\(\mathbb E_z p_i^z=p_i\). Consequently
\[
 \frac1{M^2}\sum_{i\in X,j\in Y}v_{ij}
 =\mathbb E_z\frac1{M^2}\sum_{i,j}v_{ij}^z
 \le4\tau+K/M+4\eta .
\]
Take \(4\tau<\delta/3\), then \(K/M<\delta/3\), and finally
\(|I|\) sufficiently large that \(4\eta<\delta/3\). This
contradicts the high vacancy on every selected cross pair.

The same matching bound implies that when all rows have at most
\(L\) translates and the overall density tends to one half, their
mean absolute deviation from one half tends to zero. Indeed, the
mean positive deviation tends to zero by counting the rows above
any fixed cutoff, and the mean signed deviation tends to zero.
Discard a vanishing fraction of directions so that the remaining
deviations tend uniformly to zero. The preceding argument then
gives \(v\to0\).

## Combining low and high quadratic rank

The polar form of a quadratic row \(q\) is
\[
 C(h,x)=q(x+h)+q(x)+q(h)+q(0).
\]
Write \(r\) for its rank over \(\mathbb F_2\). Its radical has
relative size \(2^{-r}\). For any affine \(\ell\), the absolute
correlation \(|\mathbb E(-1)^{q+\ell}|\) is at most \(2^{-r/2}\).
Indeed its square is the average over \(h,x\) of the sign of the
first difference of \(q+\ell\). For \(h\) outside the radical the
inner average is zero by cancellation of the nonzero linear
functional \(C(h,\cdot)\). Also \(q\) has at most \(2^{r+1}\)
distinct translates, since each first difference is one of \(2^r\)
linear functionals plus a constant.

In (1), \(B,D\) are affine when both rows are quadratic, including
linear or constant rows. In the exactly balanced case this also
gives a finite bound \(v_{ij}\le1/4\). If both rows are genuinely
quadratic, both ranks are at least two, so the two correlations
are each at most \(1/2\). If one row is affine, its derivative
is constant, and its correlation with the other balanced sign
in (1) is zero. The remaining correlation is at most one.

To prove the asymptotic bound, the high-row theorem in
*bounded_degree_rows.md* shows that the mean positive deviation
from \(1/2\) tends to zero for rows of degree at most two.
With \(p\to1/2\), the mean absolute deviation also tends to zero.
Discard \(o(n)\) directions leaving all remaining
\(|p_i-1/2|\le\eta_n\to0\). Pairs meeting a discarded direction
have vanishing relative frequency.

Fix \(R\ge1\) and split the remaining rows at rank \(R\). The low
rows have ranks \(<R\), hence a uniformly bounded number of
translates. The preceding result gives a vanishing contribution from
low-low pairs, even if the other rows are arbitrary. If their number
stays bounded their contribution also vanishes by direct counting.
For high-high pairs (1) gives
\[
 v_{ij}\le \eta_n+2^{-R/2}/2 .
\]
For low-high pairs it gives
\(v_{ij}\le\eta_n+(1+2^{-R/2})/4\).
The number of unordered low-high pairs is at most \(n^2/4\), so
their fraction among all pairs is at most \(n/(2(n-1))\).
First let \(n\to\infty\), then \(R\to\infty\). The upper limit is
at most \(1/8\).

The finite replay in *quadratic_vacancy_bound.py* checks (1)
against literal face occupancies and the finite \(1/4\) cap on
balanced pairs. It also checks the two-block parity implication on
arbitrary finite truth tables.
