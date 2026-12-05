# Bounded-degree rows in square-free hypercubes

Let \(Q_n=\{0,1\}^n\) with an order on its directions. Let \(f_i(x)\)
indicate the presence of the edge from \(x\) to \(x+e_i\), so it
depends only on the coordinates other than \(i\). Write
\(p_i=\mathbb E_x f_i(x)\). Assume no two-dimensional coordinate face
contains four present edges. Degree means the degree of the unique
multilinear polynomial over \(\mathbb F_2\) representing a row.

**Theorem.** For each fixed nonnegative integer \(d\) and each
\(0<\varepsilon<1/2\), a constant \(K(d,\varepsilon)\) bounds the
number of directions satisfying both \(\deg f_i\le d\) and
\(p_i>1/2+\varepsilon\), in every dimension. In particular, square-free
graphs whose rows all have degree at most \(d\) have limiting upper
density at most one half. The conclusion still holds if a vanishing
fraction of the rows have higher degree.

## Two ordered weights

For \(q\ge2\), suppose the rows under consideration have the form
\[
 f_i(x)=g_i(P_i(x),S_i(x)),\qquad
 P_i=\sum_{j<i}x_j\pmod q,\qquad S_i=\sum_{j>i}x_j\pmod q .
\]
The other rows may be arbitrary. Define
\[
 a_i(h)=q^{-1}\sum_{u\in\mathbb Z/q}g_i(u,h-u),\qquad
 \bar p_i=q^{-1}\sum_h a_i(h).
\]
If \(a_i(h)+a_i(h+1)>1\), two subsets of a \(q\)-element set with
sizes summing to more than \(q\) must intersect. Parametrize the
levels by their first coordinate to obtain some \(u\) with
\(g_i(u,h-u)=g_i(u,h+1-u)=1\). Parametrize them instead by their
second coordinate to obtain some \(v\) with
\(g_i(h-v,v)=g_i(h+1-v,v)=1\).

Suppose \(i<j\) both have this excess on the same \(h\), and that
\(i-1,j-i-1,n-j\ge q-1\). Choose the witness \(u\) for row \(i\)
and the witness \(v\) for row \(j\). The disjoint coordinate intervals
before \(i\), between \(i\) and \(j\), and after \(j\) can realize all
three respective residues \(u,h-u-v,v\). On the resulting face the two
\(i\)-edges have suffix weights \(h-u,h+1-u\), and the two \(j\)-edges
have prefix weights \(h-v,h+1-v\). This gives a square. Therefore the
interior indices \(q\le i\le n-q+1\) with positive level excess at
any given \(h\) have diameter less than \(q\) and number at most \(q\).
The excess per index is at most one. Averaging over \(h\) and using
convexity of the positive part gives
\[
 \sum_{i\text{ interior}}(2\bar p_i-1)_+\le q .
\]

The variation distance of a fair binomial weight on \(t\ge1\) bits
modulo \(q\) from uniform is at most \((q-1)\theta^t/2\), where
\(\theta=\cos(\pi/q)<1\). Character inversion gives the nonconstant
Fourier coefficients \(((1+e^{2\pi ik/q})/2)^t\), each of magnitude
at most \(\theta^t\). Prefix and suffix are independent, so replacing
them by independent uniform residues costs in total variation at most
the sum of their two errors. Summed over all interior rows this is at
most \((q-1)/(1-\theta)\) by the geometric series. Boundary indices
number at most \(2(q-1)\), each contributing at most one half. Thus
\[
 \sum_i(p_i-1/2)_+\le C_q,\qquad
 C_q=q/2+(q-1)+(q-1)/(1-\cos(\pi/q)).
 \tag{1}
\]
The sum may include just the rows with the prescribed representation.
The bound on boundary contributions covers cases with no interior.

## Reducing the residual degree

Fix a power of two \(q>d\) with \(q\ge2\). More generally take rows
\[
 f_i(x)=g_i(P_i(x),S_i(x))+A_i(x)\quad\text{in }\mathbb F_2,
 \qquad \deg A_i\le k\le d ,
 \tag{2}
\]
where \(A_i\) omits \(x_i\). Ordered-weight profiles remain in the same
class on every face, since freezing some coordinates adds a constant
to each of the two weights of a retained row.

For \(k\ge1\), color each increasing \((k+1)\)-tuple of selected
directions by \(k+1\) bits. Its \(j\)-th bit is the coefficient in
the \(j\)-th row's residual polynomial of the monomial on the other
\(k\) indices of the tuple. On a monochromatic set \(W\), this
coefficient depends just on the number of monomial indices preceding
its row. Thus the degree-\(k\) part involving only retained variables
is a sum of multiples of
\[
 e_a(x_{W,<i})e_{k-a}(x_{W,>i}),\qquad 0\le a\le k ,
\]
where \(e_j\) is the elementary symmetric polynomial and \(e_0=1\).
On binary inputs \(e_j=\binom{|x|}{j}\bmod2\), which depends only on
\(|x|\bmod q\) for \(j<q\). Indeed \((1+T)^q=1+T^q\) over
\(\mathbb F_2\), so the coefficients of \(T^j\) in \((1+T)^{w+q}\)
and \((1+T)^w\) coincide for \(j<q\).
These top terms can therefore be absorbed into a new ordered-weight
profile. Every monomial involving an outside coordinate vanishes or
loses a degree when that coordinate is fixed. Consequently on every
outside assignment the rows on \(W\) have representation (2) with
residual degree at most \(k-1\).

Let \(R_t(c,N)\) be a finite Ramsey number giving a monochromatic
\(N\)-set for a coloring of \(t\)-subsets with \(c\) colors. Its
finiteness follows by induction from the pigeonhole principle. For
\(t\ge2\) choose \(R_{t-1}(c,N)\) successive points and retain a
nonempty remainder. After each choice, refine the remainder until all
new \((t-1)\)-tuples among the chosen points extend with constant
color to any point in the remainder. Each refinement retains at least
a \(1/c\) fraction, and the number of refinements is bounded in terms
of \(t,c,N\). Sufficiently many starting points therefore suffice.
The induced coloring of the chosen \((t-1)\)-tuples has a
monochromatic \(N\)-set by induction.

## Preserving high density on a slice

Set \(K_0(\varepsilon)=\lceil C_q/\varepsilon\rceil\). This bounds
the number of high rows in (2) of residual degree zero by (1), since
a constant residual can be absorbed into the profile. Recursively set
\[
 N=\max\{k+1,1+\lceil K_{k-1}(\varepsilon/2)/\varepsilon\rceil\},
 \qquad K_k(\varepsilon)=R_{k+1}(2^{k+1},N).
\]
If at least \(K_k(\varepsilon)\) rows of (2) have density exceeding
\(1/2+\varepsilon\), choose a homogeneous \(N\)-set from those
directions. Freezing all other coordinates preserves square-freeness.
Averaging the densities on the resulting slices gives the original
average for the selected rows, so some slice has average greater
than \(1/2+\varepsilon\). All rows on this slice have residual degree
at most \(k-1\). At most \(K_{k-1}(\varepsilon/2)\) of them can
exceed \(1/2+\varepsilon/2\) by induction. The average is then at most
\[
 1/2+\varepsilon/2+K_{k-1}(\varepsilon/2)/(2N)<1/2+\varepsilon .
\]
This contradiction proves the induction. Start with \(g_i=0\) and
\(k=d\) for the stated theorem. Rows above the cutoff have total
average positive excess at most \(K_d(\varepsilon)/(2n)\) if all
have bounded degree. A vanishing fraction of exceptional rows adds
a vanishing amount. Let \(n\to\infty\) and then
\(\varepsilon\downarrow0\).

## Finite replay

Run *bounded_degree_rows.py* and compare its output with
*bounded_degree_rows.txt*. It checks both level witnesses by exhaustive
profile enumeration, realizes compatible witnesses on literal cube
faces, and verifies the degree reduction at every vertex of sampled
frozen faces by direct evaluation of the original multilinear
polynomials. It also checks the binomial periodicity and modular
mixing estimates.
