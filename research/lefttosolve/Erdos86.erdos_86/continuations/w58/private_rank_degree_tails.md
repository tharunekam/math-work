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

### A sharp polynomial bound for every affine fiber

For every integer \(r\ge1\) there is a constant \(K_r\) such that, on
every common affine fiber of codimension \(D\), the number of rows
whose conditional mean exceeds \(1/2\) is at most
\[
 K_r L_r(D)^2,\qquad
 L_r(D)=\sum_{j=0}^{\min(r,D)}\binom Dj,\qquad
 K_r=4\,2^{2^r}.                                                   \tag{4}
\]
The polynomial degree \(2r\) is optimal for fixed \(r\). Consequently
for every fixed \(0<\epsilon\le1/2\),
\[
 \Pr(s\ge\tfrac12+\epsilon)
 \le \exp[-\Omega_{r,\epsilon}(\alpha^{-1/(2r)})]                  \tag{5}
\]
for sufficiently small \(\alpha\). For uniform direction weights the
exponent is optimal in every sufficiently large dimension.

Fix the character space \(W\), a point \(x_0\) in the specified fiber,
and its translation space \(K=W^\perp\). Write \(V_i\) for the
character space of row \(i\), \(U_i=V_i\cap W\), and \(s_i=\dim V_i-\dim U_i\).
Join \(i,j\) mutually when all characters in \(U_i\) annihilate
\(e_j\) and all in \(U_j\) annihilate \(e_i\).
The matrix \(M_{ij}=\mathbf1\{U_i(e_j)=0\}\) over \(\mathbb F_2\)
has diagonal one and rank at most \(L_r(D)\).
Indeed \(e_j|_W\) is a column of \(D\) bits after choosing a basis,
and the \(i\)-th row evaluates the product of \(1+\ell\) over a basis
of \(U_i\), with \(\ell\) linear in these bits. Reducing Boolean powers
gives a span of at most \(L_r(D)\) multilinear monomials. Any collection
with no mutual pair therefore has size at most \(L_r(D)^2\): on its
principal submatrix \(M\circ M^{\mathsf T}=I\), and ranks multiply at
most under entrywise products.

Choose a random linear map \(\psi:\mathbb F_2^r\to K\) by drawing its
columns independently and uniformly in \(K\). For each row, the image
of \(K\to V_i^*\) under character evaluation is the entire annihilator
of \(U_i\) in \(V_i^*\), of dimension \(s_i\). Indeed this image has
annihilator \(V_i\cap K^\perp=U_i\). The slice sees every value of
these \(s_i\) residual probes with probability
\[
 \prod_{j=0}^{s_i-1}(1-2^{j-r})
 \ \ge\ \prod_{j=1}^{r}(1-2^{-j})\ \ge\ 1/4.
\]
For the last inequality remove the first factor and apply the union
bound to the remainder. Fix a slice on which at least a quarter of all
high rows have this surjectivity. Their truth tables
\(h_i(z)=f_i(x_0+\psi z)\) have their original conditional means,
because each residual evaluation occurs equally often. Partition them
by their exact truth table into at most \(2^{2^r}\) classes.

No class contains a mutual pair. Suppose \(i,j\) were such a pair,
with common truth table \(h\). Since \(e_j\) annihilates \(U_i\),
surjectivity gives \(a\in\mathbb F_2^r\) with \(\psi a\) matching
all of \(e_j\)'s evaluations on \(V_i\). Thus on the slice the
translated \(i\)-row equals \(h(z+a)\). Similarly the translated
\(j\)-row equals \(h(z+b)\) for some \(b\).
Any subset of \(\mathbb F_2^r\) of density greater than \(1/2\)
contains \(z,z+a,z+b\) for some \(z\). If \(a,b\) are independent,
some coset of their span has at least three occupied points. The
translates of \(\{0,a,b\}\) within that coset are all its three-point
subsets. For a one-dimensional span, a coset with both points occupied
suffices, and a zero-dimensional span asks only for one occupied point.
Applying this to \(\{h=1\}\) gives all four edges of an actual square
through \(x_0+\psi z\) in directions \(i,j\). This contradiction
proves (4).

On each fiber we now have
\[
 \mathbb E(s\mid\lambda)\le\tfrac12+\tfrac12\alpha K_r L_r(D)^2 .
\]
Using the preceding marked-row argument with \(D\le rk\) yields
\(\mathbb E s^{k+1}\le(1/2+\alpha K_rL_r(rk)^2/2)\mathbb E s^k\).
For \(m=\lfloor c_{r,\epsilon}\alpha^{-1/(2r)}\rfloor\), choose
\(c_{r,\epsilon}>0\) sufficiently small, then take \(\alpha\)
sufficiently small. Every factor for \(0\le k<m\) is then at most
\(1/2+\epsilon/2\). Markov gives (5) with the explicit upper bound
\(((1/2+\epsilon/2)/(1/2+\epsilon))^m\).
This also gives conditional mean at most \(1/2+o(1)\) on *every*
fiber of codimension \(o_r(\alpha^{-1/(2r)})\).
The rank-one proof above controls both tails about the actual mean.

### The rank-one exponent is sharp

For each \(t\ge1\) set \(R=2^t+1\) and \(N=R(R-1)+1\).
Friesen, Hamed, Lee and Theis construct a binary \(N\)-by-\(N\)
circulant fooling-set matrix \(A\) of rank \(R\). Its diagonal is one
and \(A_{ij}A_{ji}=0\) for \(i\ne j\). In their construction
\(A_{ij}=f(i-j)\), where the \(N\)-periodic binary sequence \(f\)
starts with \(1,0,\ldots,0\) through index \(R-1\) and satisfies
\(f(k+R)=f(k)+f(k+1)\). See Theorem 4.1 and Lemmas 4.2–4.6 in
[Fooling-sets and rank](https://arxiv.org/abs/1208.2920).

Let \(B_{ij}=1+A_{ij}\) over \(\mathbb F_2\). On \(Q_N\) retain
the direction-\(i\) edge at \(x\) when \(B_i\cdot x=0\).
Each row ignores its own axis and is a nonconstant affine halfspace.
For every pair of directions at least one of the two rows flips on the
other direction, so the graph is square-free. Its density is exactly
\(1/2\), and the degree equals \(N\) exactly on \(\ker B\).
Summing the recurrence over one period gives \(\sum f=0\) in
\(\mathbb F_2\). All row and column sums of \(A\) therefore vanish.
Since \(N\) is odd, the ambient space splits as the even-sum subspace
and the constant line. On the former \(B=A\); on the latter \(A=0\)
and \(B\) is the identity. Thus \(\operatorname{rank} B=R+1\) and
\[
  \Pr_{x\in Q_N}\{d(x)=N\}=2^{-(R+1)}.
\]
Together with the uniform rank-one upper bound this gives the sharp
stretched-exponential exponent \(1/2\) for every fixed upper-tail
threshold strictly between \(1/2\) and \(1\), along this infinite
sequence. The exact finite matrices for \(N=7,21,73,273\) are
reconstructed and checked by the companion program. 


For every fixed \(r\ge1\) this gives an obstruction on \(n=N^r\)
axes indexed by words of length \(r\) in \([N]\). For row \(i\)
test the \(r\) parity probes with coefficients
\(\chi_{i,a}(e_j)=B_{i_a j_a}\) for \(1\le a\le r\), retaining an
edge when all probes vanish. Every probe ignores the row's own axis.
For any \(i\ne j\), choose a position where the words differ. In
that position either \(\chi_{i,a}(e_j)\) or \(\chi_{j,a}(e_i)\) is one,
so there is no full square. The private probes of each row are
independent: they are nonconstant one-coordinate functions on the
axis index set \([N]^r\), and varying a single index coordinate
rules out any nontrivial linear dependence. Thus \(p=2^{-r}\).
All probes together have rank at most \(r(R+1)\), since within
each index position they are pullbacks of the rows of \(B\). Hence
\[
   \Pr(d=n)\ge 2^{-r(R+1)}
       =\exp[-O_r(n^{1/(2r)})].
\]
The first rank-two tensor has 49 axes;
the replay checks every directional square criterion and the exact
rank of its combined probe space.

For any sufficiently large dimension \(n\), choose the smallest \(t\)
with \(N^r\ge n\), and restrict the tensor graph to a coordinate
\(n\)-face through the origin. Consecutive values of \(N^r\) differ
by at most a fixed factor depending only on \(r\). The restricted probes
retain total dimension at most \(r(R+1)=O_r(n^{1/(2r)})\).
Every root in their common kernel still has degree \(n\).
This proves the lower bound \(\exp[-O_r(n^{1/(2r)})]\) for the
largest possible upper-tail probability in each dimension, completing
the sharpness claim for (5). The same fibers, with every row of mean
one, attain order \(D^{2r}\) high rows along an unbounded sequence of
codimensions \(D\). Thus a lower power in (4) cannot hold uniformly.

The exact replay includes all square-free \(Q_2,Q_3\) graphs, all
affine fibers and all candidate linear slices for their actual row
ranks. It checks surjectivity frequencies, translated-table readbacks,
mutual exclusions, and the three-translate statement for every truth
table through three bits. It also retains the separate residual-rank
intersection checks, the marked moment calculations, and explicit
lower examples. These are finite executable checks of the written
arguments; the asymptotic result is proved above.
