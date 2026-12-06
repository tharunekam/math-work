# Three-coordinate tests for a surplus in edge and vacancy density

Let \(H\subseteq Q_n\) be square-free. Write \(p\) for its edge
density and \(v\) for its empty-square frequency. For each row
indicator \(f_i\), let \(D_j f_i(x)=f_i(x)+f_i(x+e_j)\)
over \(\mathbb F_2\). On a uniform ordered triple of distinct axes
and a uniform cube vertex define
\[
 \Delta=\Pr[D_jD_k f_i=1],\qquad
 \Gamma=\Pr[D_k(D_j f_i+D_i f_j)=1].
\]
The first counts odd parity among the four parallel direction-\(i\)
edges of the selected three-cube. The second compares opposite
square parities in that cube. If a vertex switching function \(g\)
adds \(D_i g\) to each row, then \(\Gamma\) stays fixed even when \(g\)
has unbounded complexity. The three third derivatives of \(g\)
contributed in the three axis positions are identical. Equivalently
\(\Gamma\) is two thirds of the fraction of three-cubes on which
the three parallel-edge parities are not all equal.

For every \(3\le m\le n\), both finite estimates hold:
\[
\begin{aligned}
 2p+v-1&\le \frac1m+
       \frac{14}{4}\binom{m-1}{2}\Delta,                              \tag{1}\\
 2p+v-1&\le \sqrt{\frac1m+\frac{m-2}{2}\Gamma}
                    +\frac{m-2}{2}\Gamma .                           \tag{2}
\end{aligned}
\]
Thus if \(2p+v-1\ge\epsilon>0\), the respective tests satisfy
\(\Delta\ge\epsilon^3/14\) for \(n\ge\lceil2/\epsilon\rceil\)
and \(\Gamma>\epsilon^4/4\) for \(n\ge\lceil2/\epsilon^2\rceil\).
Here \(\epsilon\le1/2\), since on each square its edge count divided by
two plus its empty indicator is at most \(3/2\).
These conclusions include density \(1/2\) with positive vacancy.

## Affine approximants with linear error

On \(Q_m\) allow an arbitrary affine Boolean approximant \(h_i\)
ignoring its own axis, and let \(\delta\) be the mean Hamming error
over all rows. The approximants need not be square-free.
Denote their full-square frequency by \(u'\). A changed edge occupies
at most four times its relative mass in square incidences, so
\(u'\le4\delta\), \(v\le v'+4\delta\), and \(p\le p'+\delta\).
Let \(a\) be the fraction of rows identically one in the approximant.

On a pair of nonconstant rows their means are both \(1/2\).
If either affine row flips in the other's direction there can be
neither a full nor an empty square. Otherwise both parallel pairs
are constant, and the full- and empty-square frequencies agree
because the two bits have the same balanced marginal. A pair
containing an identically zero row has nonpositive excess
\(p_i'+p_j'+v_{ij}'-1\): both copies of the other row must be absent
for vacancy. An identically one endpoint costs at most \(1/2\) if
the other endpoint is balanced, and two such endpoints cost at most
one. Consequently \(2p'+v'-1\le u'+a\). If at least two rows are
identically one, freeze all other directions and restrict the actual
graph to those rows. In every such face it retains at most three
quarters of the edges, by averaging over its coordinate squares.
Hence \(\delta\ge a/4\). With zero or one full row, \(a\le1/m\).
In all cases
\[
                       2p+v-1\le1/m+14\delta .                     \tag{3}
\]

Choose \(m\) uniform distinct axes and a uniform basepoint \(y\).
On this coordinate face approximate row \(i\) by its affine Taylor
polynomial \(f_i(y)+\sum_{j\ne i}(x_j+y_j)D_j f_i(y)\).
For the changed transverse bits \(j_1,\ldots,j_b\), expansion of
the product of translations \(T_j=I+D_j\) gives a remainder
equal to the sum over pairs \(a<c\) of
\(D_{j_a}D_{j_c} f_i\) evaluated at \(y+\sum_{h<a}e_{j_h}\).
Indeed in the expansion group each monomial of degree at least two
by its two largest positions. The intervening earlier factors
give those translations. The same argument for order \(k\) groups
by the largest \(k\) positions and truncates at degree \(k-1\).

The point where a remainder is evaluated is uniform, and each
selected direction triple, averaged over the random marking and
the positions of its changed bits, is uniform. The expected number
of remainder terms is \(\binom{m-1}{2}/4\). A union bound therefore
bounds the expected Hamming error by that coefficient times \(\Delta\).
Averaging (3) proves (1). Set \(m=\lceil2/\epsilon\rceil\) and
use \(\binom{m-1}{2}\le2/\epsilon^2\) for its explicit consequence.

## Higher derivatives and positive degree deviations

For \(k\ge1\), let \(\Delta_k\) be the probability that the \(2^k\) parallel \(i\)-edges indexed by a uniform transverse \(k\)-face have odd total. Put \(s(x)=\deg_H(x)/n\). For every \(k+1\le m\le n\) and \(\eta>0\), the constants for degree \(k-1\) in [the marked algebraic degree theorem](marked_algebraic_degree.md) give
\[
 \mathbb E(s-1/2)_+\le\eta+\frac{K(k-1,\eta)}{2m}
     + L(k-1,\eta)\,2^{-k}\binom{m-1}{k}\Delta_k.                 \tag{4}
\]
In the preceding Taylor expansion retain all terms of degree less than \(k\); the marked edge's own coordinate is unused. Group the remaining terms by their largest \(k\) transverse indices. The expected number of such groups is \(2^{-k}\binom{m-1}{k}\), and each group evaluates one \(k\)-th derivative at a uniform root. Apply the marked theorem to these Taylor approximants on the actual random face, then average. At a fixed vertex the normalized restricted degree has expectation \(s(x)\) over the random direction set, giving the claimed inequality by Jensen.

Thus in any cofinal sequence with a fixed positive fraction of vertices of degree at least \((1/2+\epsilon)n\), **every fixed** \(k\) occurs with \(\liminf\Delta_k>0\). Choose \(\eta\) below the degree deviation and then \(m\) large enough for the middle term in (4). In particular this condition is necessary for a superhalf edge density, and also for a fixed positive surplus in \(2p+v-o\), where \(o\) counts faces with two parallel edges. For the latter, put \(u=2s-1\); the identity \(\mathbb E u^2=n^{-1}+(1-n^{-1})(v-o)\) and \(u^2+u\le2u_+\) give the assertion. For every fixed \(k\), the existence of cofinal near-maximizers with \(\Delta_k\to0\) would therefore imply the unrestricted half bound. Conversely when the half bound holds, constant-density \(1/2\) examples with linear edge indicators have \(\Delta_k=0\) for all \(k\ge2\). At order one, in contrast, \(\Delta_1\ge p(np-1)/(n-1)\). At a corner having both selected edges, one of the far edges must be absent. For a uniform ordered pair the probability that the \(i\)-edge at the sampled end is present and its opposite is absent is \(\Delta_1/2\), by translation symmetry. The same applies to \(j\). Jensen for \(\deg(x)(\deg(x)-1)\) gives the claimed lower bound. Thus the near-maximizer equivalence here starts at order two.

## Square parity and the positive rows

On a fixed coordinate \(m\)-face put \(b_i=2p_i-1\),
\(q_{ij}=\Pr[D_j f_i+D_i f_j=1]\), \(d_{ij}=\min(q_{ij},1-q_{ij})\),
and let \(\bar d\) be the mean over distinct pairs. For a fixed pair
write \(f_k\) for the probability of \(k\) edges. Then
\(q_{ij}=f_1+f_3\) and
\[
 b_i+b_j=f_3-f_1-2v_{ij}.
\]
Write \(\sigma_i=2f_i-1\). Four-corner averaging gives
\(\mathbb E\sigma_i\sigma_j=v_{ij}-o_{ij}\), where \(o_{ij}\)
is the probability of two parallel retained edges. If both rows
have positive bias, \(v_{ij}\le q_{ij}/2\), and always
\(v_{ij}\le1-q_{ij}\). It follows that their *signed* inner
product is at most \(d_{ij}\), including pairs of negatively
correlated rows. Jensen's inequality on the sum over the positive
rows therefore gives
\[
 \mu^2\le1/m+\bar d,\qquad
 \mu=m^{-1}\sum_i(b_i)_+ .
\]
When \(q_{ij}\le1/2\), the pair price excess
\((f_3-f_1)/2\) is at most \(d_{ij}/2\). When \(q_{ij}>1/2\), use
\(p_i+p_j+v_{ij}-1\le[(b_i)_++(b_j)_+]/2+d_{ij}\).
Averaging gives \(2p_m+v_m-1\le\mu+\bar d\).

On a random \(m\)-face, for a fixed marked pair, compare the
square parity at two independent uniform assignments of the other
\(m-2\) bits. The probability of difference is \(2q_{ij}(1-q_{ij})
\ge d_{ij}\) conditionally on the face. Connect the two assignments
by flipping the differing bits in an independent random order.
The expected path length is \((m-2)/2\), and each step, after
averaging over the original random face and markings, compares
a uniform pair of opposite square parities in a three-cube.
Thus \(\mathbb E\bar d\le(m-2)\Gamma/2\). Jensen for the
square root proves (2). For \(m=\lceil2/\epsilon^2\rceil\) and
\(\Gamma\le\epsilon^4/4\), its right side is at most
\((\sqrt3/2+1/8)\epsilon<\epsilon\).

If \(\Gamma=0\), each pair's square parity is constant everywhere,
though it may differ between pairs. Any two strictly positive
biases force their pair parity to be odd, since purely even
square-free faces have at most two edges. Their sign functions
are consequently orthogonal. Bessel's inequality against the
constant function gives
\[
             \sum_i (2p_i-1)_+^2\le1,\qquad
             2p+v\le1+1/\sqrt n .
\]
Odd-face regular graphs on \(Q_{4^t}\) attain equality in the
second bound, as in [the quadratic switching note](quadratic_switch_and_row_xor.md).
The zero-variation case includes all vertex switches of affine
row signings whose switched graphs are square-free. Conversely a
signing with constant pair parities is a vertex switch of an affine
one: choose one oriented coefficient for each prescribed pair
parity and subtract this affine signing. The remaining edge
cochain has zero parity on each square. Summing it along a path
from the origin defines a vertex phase independent of the path,
since adjacent different flips can be interchanged and consecutive
identical flips cancel.


## Sensitivity of square parity and distance from a common vertex switching

For each pair form the sign \(C_{ij}(x)=(-1)^{D_jf_i+D_if_j}\)
on the other \(n-2\) bits. The normalized total influence of this
sign, averaged over pairs, is exactly \(\Gamma\). With normalized
Walsh coefficients this says
\[
 \Gamma=\mathbb E_{i<j}\sum_{S\subseteq[n]\setminus\{i,j\}}
                   \frac{|S|}{n-2}\widehat C_{ij}(S)^2 .
\]
Thus a fixed price gap forces a positive average mass on levels of
degree proportional to \(n\) in these *switch-invariant* functions.
More explicitly, if \(\Gamma>h\), then the mean mass at levels
\(|S|\ge h(n-2)/2\) is at least \(h/2\), since the full mass is one.

For instance, if each square-parity function is unate in the
outside bits, with arbitrary orientations for different pairs,
then \(\Gamma\le1/\sqrt{n-2}\). After orienting a unate sign
monotonically, each influence equals the magnitude of the
corresponding level-one Walsh coefficient: its edge difference has
one sign. Cauchy--Schwarz and Parseval bound their sum by
\(\sqrt{n-2}\). The same conclusion asymptotically holds if the
average normalized total influence tends to zero, with no unateness
assumption. Equation (2) then gives \(2p+v\le1+o(1)\). With unate
square parities its finite error is \(O(n^{-1/8})\).
The edge rows themselves may be switched by arbitrary vertex
phases, subject only to square-freeness of the graph whose price
is measured.

A change of relative edge mass \(a\) affects \(\Gamma\) by at most
\(8a\), since its defining test reads eight uniformly sampled edge
incidences. Hence if \(2p+v-1\ge\epsilon\) and
\(n\ge\lceil 2/\epsilon^2\rceil\), every approximation
\(D_i g+\ell_i\) by a *single arbitrary vertex function* \(g\)
and separate affine rows \(\ell_i\) incurs mean Hamming error
greater than \(\epsilon^4/32\). The approximants may contain full
squares. Their test density is zero, so no preservation hypothesis
is needed for this distance bound.

## Equivalent criteria on the original extremal limit

To pad a graph on \(Q_n\) into \(Q_N\), copy every old row
independently of the new bits, and in each new direction retain
one of the two transverse parity halves. Every square meeting
a new direction has one edge in that direction, so remains
square-free and covered. Hence \(p'-1/2=(n/N)(p-1/2)\) for
\(N>n\ge2\). Each of the two three-coordinate test densities is
multiplied by \((n)_3/(N)_3\): the affine new rows have vanishing
second differences, and every second difference of an old row
using a new bit vanishes. Here \((n)_3=n(n-1)(n-2)\).

For either test \(z=\Delta,\Gamma\), an edge-near-maximizing
cofinal sequence with \(z\to0\) exists if and only if the
unrestricted limiting edge density is \(1/2\). The forward
direction is (1) or (2) with fixed \(m\), then \(m\to\infty\).
For the converse use the transverse parity construction of
density \(1/2\), which has both tests zero. In particular
\(\Gamma\) provides an alternative criterion invariant under
vertex switching. It requires existence of an asymptotically
maximizing sequence satisfying this new condition.

Write \(V_z(\lambda)=\sup(p-\lambda z)\) on the set of cofinal
limiting pairs for square-free graphs and \(p_*=\sup p\).
Padding closes this set under
\((1/2+u,z)\mapsto(1/2+tu,t^3z)\) for \(0\le t\le1\).
For any fixed finite \(\lambda>0\), \(V_z(\lambda)=1/2\)
if and only if \(p_*=1/2\). More precisely, if
\(R_z=\sup_{u>0}u^3/z\), with zero for an empty index set, then
\[
 \lim_{\lambda\to\infty}\sqrt\lambda\,(V_z(\lambda)-1/2)
       =\frac{2}{3\sqrt3}\sqrt{R_z}.
\]
This remains an extended-real statement for \(z=\Gamma\).
Indeed maximizing \(tu-\lambda t^3z\) over positive \(t\)
gives the displayed value divided by \(\sqrt\lambda\);
for each fixed feasible positive \(u,z\) the optimizing
\(t=\sqrt{u/(3\lambda z)}\) lies in \([0,1]\) eventually.
This gives a lower limit by padding, and the unconstrained
one-variable maximum is also an upper bound for every feasible pair.
For \(z=\Delta\), (1) gives \(R_z\le7/4\), since a positive edge
surplus \(u\) gives \(2p+v-1\ge2u\).
No positive unrestricted surplus or maximizing sparse-test
sequence is known.
