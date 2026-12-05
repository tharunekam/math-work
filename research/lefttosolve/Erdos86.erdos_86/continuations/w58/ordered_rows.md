# Ordered directional indicators and the half-density bound

Let \(H\) be a square-free subgraph of \(Q_n\), with vertices sampled
uniformly. Write \(f_i(x)\) for the indicator of the edge from \(x\)
in direction \(i\), \(p_i=\mathbb E f_i\), and \(R_j f(x)=f(x+e_j)\).
In particular \(R_i f_i=f_i\).

**Ordered estimate.** For any distinct axes \(i_1,\dots,i_k,t\),
\[
 \sum_{a=1}^k(2p_{i_a}-1)_+
 \le 1+\sum_{a<b}
  \mathbb P\big(R_{i_b}f_{i_a}\ne R_t f_{i_a}\big).                 \tag{1}
\]
Only discrepancies for a later axis acting on an earlier row enter
the bound. The auxiliary axis \(t\) may depend on the ordering.

## Propagating one matching

Split a cube graph into its lower facet \(A\), its upper facet \(B\),
and its new-direction crossing sites \(T\). Write \(N\) for the number
of sites, \(A^t\) for a translate along a fixed old axis \(t\), and
\(\lambda=|E(A^t)\setminus E(B)|/N\). Discarding the \(t\)-edges from
both facets and the extension is permitted. Square-freeness makes \(T\)
independent in \(A\cap B\).

Take any matching \(M\) in \(J=A\cap A^t\). Write \(D\) for its
unmatched vertices, so \(|D|=N-2|M|\). At most \(\lambda N\) edges
of \(M\) have both endpoints in \(T\): they belong to \(A^t\) but
cannot belong to \(B\). The translated matching \(M+t\) is again in
\(J\), so at most \(\lambda N\) edges of \(M\) have both endpoints
in \(T+t\). Each of \(T,T+t\) therefore occupies at most
\(|M|+\lambda N\) matched vertices. Inclusion-exclusion on \(D\)
gives
\[
 |D\cap T\cap(T+t)|\ge(2|T|-N)_+-2\lambda N .
\]

Intersect the enlarged graph with its \(t\)-translate. Its lower
facet is \(J\), its upper facet is \(B\cap B^t\), and its rungs occur
at \(T\cap(T+t)\). Keep \(M\) in the lower facet. In the upper
facet a horizontal copy of \(e\in M\) survives unless \(e\) or
\(e+t\) belongs to \(E(A^t)\setminus E(B)\), costing at most
\(2\lambda N\) matching edges. The new rungs at \(D\cap T\cap(T+t)\)
avoid both horizontal matchings. Their union is a matching \(M'\) with
\[
 |M'|\ge 2|M|+(2|T|-N)_+-4\lambda N.
\]
Thus the matched-vertex fraction grows by at least
\((2|T|/N-1)_+-4\lambda\). For exact translated facets it pays for
every positive excess with an increase in that fraction.

The loss coefficient is attained on three axes. In the lower
\((i,t)\)-facet take both \(i\)-edges and no \(t\)-edges. In the
upper facet take only the \(i\)-edge at \(t=1\). For \(T\) use both
sites at \(t=0\) and one at \(t=1\). The extension is square-free,
\(\lambda=1/4\), and \(|T|/N=3/4\). The old intersection has a
perfect matching. Each \(t\)-layer of the enlarged intersection
consists of one lower \(i\)-edge, a rung meeting it, and an isolated
vertex. Its maximum matched fraction is \(1/2\).

## Applying the matching on nested slices

Choose a uniform vertex \(z\). Start with its \(t\)-line, retaining
no edges, and then free the axes \(i_1,\dots,i_k\) in that order.
Coordinates not yet freed keep their values at \(z\). At every stage
discard all \(t\)-edges and retain all other available edges of \(H\).
The lower facet at stage \(b\) has \(i_b=z_{i_b}\), and the upper one
has the opposite bit. Use the preceding matching update at each step
with the same \(t\), starting with the empty matching. Write
\(P_b(z)\) for the crossing density and \(\lambda_b(z)\) for the
one-sided loss relative to the translated lower facet. The final
matched fraction is at most one, so
\[
 \sum_b(2P_b(z)-1)_+\le 1+4\sum_b\lambda_b(z).
\]

The average of \(P_b(z)\) is \(p_{i_b}\). Prior axis \(i_a\) contributes
to the loss when a uniform lower-facet vertex \(x\) has
\(R_t f_{i_a}(x)=1\) and \(R_{i_b}f_{i_a}(x)=0\). Averaging also over
\(z\) makes \(x\) uniform over the whole cube. Each lost edge was
counted at both endpoints, and the two binary indicators have equal
means. Therefore
\[
 \mathbb E_z\lambda_b(z)=\tfrac14\sum_{a<b}
 \mathbb P(R_{i_b}f_{i_a}\ne R_t f_{i_a}).
\]
Average the telescoped inequality and apply convexity to each
positive part to obtain (1).

## Extracting an ordering from a finite set of row profiles

Fix \(\varepsilon>0\) and an integer \(k\) with \(2k\varepsilon>1\).
Call a direction high if \(p_i>1/2+\varepsilon\). Suppose that for
every high direction \(i\), its transverse rows \(R_jf_i\) over other
high directions \(j\) can be partitioned into at most \(L\ge1\) classes
of diameter at most \(\delta\) in disagreement probability. Define
\(N_0=1\) and \(N_k=1+L N_{k-1}=\sum_{r=0}^kL^r\). From \(N_k\)
high directions select \(i_1\), then keep a largest class among the
remaining candidates. Repeat to select \(i_1,\dots,i_k\) and a final
candidate \(t\). For each earlier row, all later chosen axes lie in
the same class as \(t\). Equation (1) would give
\[
 2k\varepsilon<\sum_a(2p_{i_a}-1)_+\le1+\tbinom{k}{2}\delta.
\]
Consequently if
\(1+\binom{k}{2}\delta\le2k\varepsilon\), fewer than \(N_k\)
directions can be high. With exact equality classes \(\delta=0\),
one may take \(k=\lceil1/(2\varepsilon)\rceil\).

For fixed \(\varepsilon,\delta,k\) satisfying this inequality,
\(N_k=o(n)\) suffices to force the overall density to be at most
\(1/2+\varepsilon+o(1)\). Thus uniformly bounded numbers of row
profiles at each required accuracy give the limiting half bound.
The same holds for \(L=n^{o(1)}\), with the growth condition imposed
only on the high directions for each fixed positive \(\varepsilon\).

## Fourier concentration and biased quadratics

For a row \(f_i\), use Walsh characters on \(\mathbb F_2^n\),
orthonormal for the uniform probability measure. Suppose all but
\(\eta\) of its squared Fourier mass lies in a subspace of characters
of dimension \(s\). Divide transverse directions into classes by their
signs on a basis of this subspace. There are at most \(2^s\) classes.
For two axes \(j,t\) in one class, Parseval and the binary range give
\[
 \mathbb P(R_j f_i\ne R_t f_i)
 =4\sum_{\gamma:\ \chi_\gamma(e_j)\ne\chi_\gamma(e_t)}
            |\widehat f_i(\gamma)|^2 \le 4\eta .
\]
This proves the half bound for sequences in which, for each fixed
excess and each required positive tolerance, every high row has the
indicated Fourier approximation with \(s=o(\log n)\). In particular
it applies to exact functions of a bounded number of parity bits, with
the parities chosen separately for each row. A fixed number of Walsh
frequencies also has bounded span.

Now suppose each row is a polynomial \(q:\mathbb F_2^n\to\mathbb F_2\)
of degree at most two, interpreted as its zero-one indicator. Let
\(B(x,h)=q(x+h)+q(x)+q(h)+q(0)\) be its polar bilinear form,
\(K\) its radical, and \(r\) its rank. Its signed bias
\(\beta=\mathbb E_x(-1)^{q(x)}\) satisfies
\[
 \beta^2=\mathbb E_{x,h}(-1)^{q(x+h)+q(x)}
 =2^{-r}\mathbb E_{h\in K}(-1)^{q(h)+q(0)}.
\]
The inner character sum over \(x\) vanishes off \(K\), and
\(q(h)+q(0)\) is linear on \(K\). Nonzero bias gives
\(\beta^2=2^{-r}\) and \(q(x+h)=q(x)\) for every \(h\in K\).
Conversely a translation stabilizing \(q\) must lie in \(K\). The
number of distinct translates is thus exactly \(2^r=\beta^{-2}\).
On a high row \(|\beta|=2p_i-1>2\varepsilon\), so
\(L=\lceil(2\varepsilon)^{-2}\rceil\) suffices independently of
dimension. The ordering argument proves the asymptotic half-density
bound for all square-free graphs whose directional indicators are
quadratic polynomials over \(\mathbb F_2\), without bounding their
ranks in advance. General cube subgraphs need not satisfy these
profile or Fourier hypotheses.

## A shattering condition for any counterexample

For each row \(i\), form the family of vertex sets
\(\mathcal F_i=\{\{x:R_jf_i(x)=1\}:j\ne i\}\). Its VC dimension \(v_i\)
is the largest number of vertices on which this family realizes all
binary patterns. For \(0<\delta\le1\), the family has a partition of
disagreement diameter at most \(\delta\) with at most
\[
                         (8e/\delta)^{2v_i}                           \tag{2}
\]
parts. Here the disagreements are measured under uniform sampling of
the vertices, as in (1).

Indeed take a maximal family of \(M\) sets mutually separated by more
than \(\alpha=\delta/2\). Assign each remaining set to a member within
\(\alpha\). It remains to bound \(M\). The cases \(M=1\) or \(v_i=0\)
are immediate. Otherwise sample
\(q=\lceil(2\log M+1)/\alpha\rceil\) independent vertices. The
probability of missing the difference of any pair is at most
\(\binom M2 e^{-\alpha q}<1\). Some sample therefore gives distinct
traces for every member. If \(q<v_i\), then \(M\le2^{v_i}\).
Otherwise the Sauer–Shelah bound gives
\(M\le\sum_{l=0}^{v_i}\binom ql\le(eq/v_i)^{v_i}\). Put
\(z=(\log M)/v_i\); then \(q/v_i\le(2z+2)/\alpha\), and
\[
  e^z\le(2e/\alpha)(z+1)\le(4e/\alpha)e^{z/2}.
\]
This proves (2), with natural logarithms throughout.

In particular suppose the whole graph has density at least
\(1/2+\varepsilon\), where \(0<\varepsilon<1/2\), and now call a row
high when \(p_i>1/2+\varepsilon/2\). There are at least
\(\varepsilon n/(1-\varepsilon)\) high rows by averaging and \(p_i\le1\).
Take \(k=1+\lceil1/\varepsilon\rceil\) and
\(\delta=\min\{1,(k\varepsilon-1)/\binom{k}{2}\}>0\). Consider the
high rows with
\[
         v_i\le\frac{\log n}{4k\log(8e/\delta)} .
\]
By (2) they have at most \(L=\lfloor n^{1/(2k)}\rfloor\) classes
apiece, also after restricting columns to these same rows.
Since \(1+\binom{k}{2}\delta\le k\varepsilon\), the ordering
argument bounds their number by less than
\(\sum_{r=0}^k L^r\le(k+1)\sqrt n\). Thus at least
\[
           \frac{\varepsilon}{1-\varepsilon}\,n-(k+1)\sqrt n
\]
directions both have density above \(1/2+\varepsilon/2\) and
shatter more than \(\log n/[4k\log(8e/\delta)]\) vertices via their
single-coordinate translates. The witness vertices may differ by row.
For each fixed excess this lower bound on the number of directions
is linear for sufficiently large \(n\). In particular, uniformly
\(o(\log n)\) transverse VC dimension among the high rows rules out
that fixed excess.

The integer replay in *ordered_rows.py* checks the ordered inequality
and the quadratic translation counts. Its expected output is in
*ordered_rows.txt*.
