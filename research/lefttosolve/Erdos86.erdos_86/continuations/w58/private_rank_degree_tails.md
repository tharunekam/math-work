# Pointwise upper tails for degree under private parity approximations

Let \(f_i(x)\) indicate retention of the incident edge at a uniform
vertex \(x\) of \(Q_n\). Give direction \(i\) weight \(\pi_i\ge0\),
with \(\sum_i\pi_i=1\), and put
\[
       s(x)=\sum_i\pi_i f_i(x),\qquad \alpha=\max_i\pi_i .
\]
Assume the graph is square-free. For rows of private parity rank at
most \(r\ge1\), let \(C_r\) bound the total positive directional
surplus on any coordinate face in this class, as in
[the finite private-rank bound](private_parity_vacancy_price.md).
For every integer \(m\ge1\),
\[
 \mathbb E(2s)^m
 \le \exp\!\left(\frac{2C_r\alpha(2^{rm}-1)}{2^r-1}\right).
 \tag{1}
\]
In particular, if \(m=\lfloor r^{-1}\log_2(1/(C_r\alpha))\rfloor
\ge1\), then
\[
 \Pr\{s\ge(1+\epsilon)/2\}\le e^2(1+\epsilon)^{-m}.
\]
For every fixed \(r,\epsilon>0\) this is a power-law decrease with
effective dimension \(1/\alpha\). It controls the actual degree of
a uniformly chosen vertex without an assumption on the edge density
or on the vacancy.

### An arbitrary common linear condition

Let \(W\) be any character space of dimension \(D\) and fix the
character values \(\lambda\) on it. They partition the axes into
at most \(2^D\) classes by the evaluations \(e_i|_W\). In each
class select the axes whose conditional mean exceeds one half.
On a coordinate face \(J\) spanned by these selected directions,
the \(\lambda\)-fiber is either empty, the whole face, or one
parity shore of that face: every moving coordinate adds the same
evaluation vector. In the nonempty case the uniform shore mean of
each incident row \(i\in J\) equals its uniform mean on that face,
since flipping \(i\) interchanges shores and preserves its own
edge indicator. The same statement holds for errors of approximants
that ignore their own axes. Empty classes contribute zero.

The finite surplus bound on the entire graph restricted to each
nonempty face of this form is at most \(C_r\). Averaging over such
faces inside the fiber yields
\(\sum_{i:\,e_i|_W=a}(\mathbb E[f_i\mid\lambda]-1/2)_+\le C_r\)
for each class \(a\). Thus everywhere on the quotient
\[
         \mathbb E[s\mid\lambda]\le \tfrac12+2^D C_r\alpha .
 \tag{2}
\]
Choose \(k\) directions independently with law \(\pi\), allowing
repetition. Their product indicator is measurable with respect to
the span of their probe spaces, of dimension at most \(rk\).
Multiply (2) by that indicator and average over both roots and
direction draws. The result is
\(\mathbb E s^{k+1}\le(1/2+2^{rk}C_r\alpha)\mathbb E s^k\).
Its iteration and \(1+u\le e^u\) prove (1).

### A positive upper tail forces individual-row complexity

For general square-free \(f_i\), let \(f_i'\) be private rank-\(r\)
Boolean approximants ignoring their own axes, and set
\(\delta=\sum_i\pi_i\Pr\{f_i\ne f_i'\}\). Let \(M(\gamma,r)\)
denote the [finite high-bias row bound](row_translation_entropy.md).
For an integer \(k\ge1\) and \(0<\gamma<1\), put
\[
 a=\tfrac12+\tfrac{\gamma}{2}+
      \tfrac{\alpha}{2}2^{rk}M(\gamma,r).
\]
For \(a<t\le1\),
\[
 \Pr\{s\ge t\}(t-a)t^k
 \le a^{k+1}+(16/\gamma^2+k)\delta .                         \tag{3}
\]

Indeed use the preceding face restriction for any \(W\) with
\(\dim W\le rk\). On a given face, directions with signed bias below
\(\gamma\) cost at most \(\gamma/2\) in positive surplus per unit
weight. At most \(M(\gamma,r)\) high-bias directions have error
at most \(\gamma^2/32\), costing at most \(\alpha M/2\).
The remaining directions cost at most 16 times their weighted error
divided by \(\gamma^2\). Averaging on each fiber and over its
at most \(2^{rk}\) direction classes gives
\[
 \mathbb E[s\mid\lambda]\le a+
  (16/\gamma^2)\mathbb E\Big[\sum_i\pi_i|f_i-f_i'|\;\Big|\;\lambda\Big].
\]
This uses the actual face error rather than dividing by a small
fiber probability. Multiply by each sampled product of approximant
rows, at most one, and average over the sampled axes and the vertex.
Writing \(s'=\sum_i\pi_i f_i'\), obtain
\(\mathbb E[(s-a)(s')^k]\le16\delta/\gamma^2\).
Since \(\mathbb E|s-s'|\le\delta\), replacing \((s')^k\) by \(s^k\)
costs at most \(k\delta\). On \(s<a\) the negative contribution
of \((s-a)s^k\) is bounded in magnitude by \(a^{k+1}\). This proves
(3).

If \(t=1/2+\epsilon\) and \(\Pr(s\ge t)\ge q>0\), fixed independent
of dimension, then a positive mean approximation error depending
only on \(q,\epsilon\) is unavoidable for every
\(r\le c\sqrt{\log_2(1/\alpha)}\) with fixed \(c<\sqrt2\) and
\(\alpha\) sufficiently small. Take \(\gamma=\epsilon/2\), then
choose fixed \(k\) so that
\((1/2+\epsilon/2)^{k+1}<q(\epsilon/2)t^k/2\).
The formula for \(M\) gives \(2^{rk}M\alpha\to0\), since its leading
base-two logarithm is \(r^2/2\).
Eventually \(a\le1/2+\epsilon/2\), and (3) proves the claim.
The top-coefficient approximation of the signed rows then gives
\(\sum_i\pi_i H_i=\Omega_{\epsilon,q}(\log\log(1/\alpha))\) for
their individual Walsh entropies. This conclusion also covers graphs
whose aggregate \(2p_\pi+v_\pi\) stays at or below one.

### Rank one admits two-sided concentration

In the rank-one case write each nonconstant \(f_i\) as an affine
halfspace with nonzero character \(\chi_i\). Among any selected
unweighted axes, equal characters can occur only as a single
complementary pair; cancel its two centered rows. For every set
\(S\) of the remaining distinct characters, form the binary matrix
\(M_{ij}=1+\chi_i(e_j)\). Its diagonal is one. If \(i\ne j\) and
both off-diagonal entries were one, both rows would be invariant
across their mutual square and their distinct affine halfspaces would
meet, producing a full square. Hence the entrywise product
\(M\mathbin{\circ}M^\mathsf T\) is the identity. Put
\(d=\dim\langle\chi_i:i\in S\rangle\). The evaluation matrix has
rank at most \(d\), so \(\operatorname{rank} M\le d+1\). Expanding
a rank factorization as a sum of rank-one matrices shows that the
rank of an entrywise product is at most the product of the ranks.
Consequently \(|S|\le(d+1)^2\).

Repeatedly remove a basis from the remaining characters. Whenever
their number is \(u\ge4\), the basis size is at least \(\sqrt u/2\);
hence the square root of the remaining number drops by at least
\(1/4\). The last three require at most three more sets. On a
selection of \(m\) axes this uses at most \(6\sqrt m\) independent
sets (the very small values follow directly). Within each set
the centered rows are independent fair signs scaled by \(1/2\).
Hölder with as many equal exponents as there are sets, and the
usual bounded-variable moment bound inside each set, show that
for every real \(u\)
\[
   \mathbb E\exp\!\left(u\sum_{i\in S_0}(f_i-p_i)\right)
      \le \exp(u^2 (6\sqrt m)m/8)
\]
for each original selection \(S_0\) of \(m\) distinct axes.
Constant rows and canceled pairs have zero centered sum.

For arbitrary \(\pi\), take \(m=\lfloor1/\alpha\rfloor\). The
vector \((m\pi_i)_i\) lies in the convex hull of incidence
vectors of \(m\)-subsets. Indeed any nonintegral vector has two
fractional entries, and moving a common amount between them in
either direction until an entry is integral expresses it as a
convex combination of points with fewer fractional entries. Draw
a subset with these marginals. Jensen on its centered exponential,
followed by the preceding bound and Chernoff, gives
\[
  \Pr\{|s-\mathbb E s|\ge t\}
      \le 2\exp(-t^2\sqrt{\lfloor1/\alpha\rfloor}/3).
\]
This finite bound is a consequence of square-freeness and the rank-one
row representation; the rows need not be independent.
