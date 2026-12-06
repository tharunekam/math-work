# Directional vacancies with one private parity, and the limiting vacancy region

Use the full Boolean cube with uniform vertex \(x\). The incident indicator
in direction \(i\) is \(f_i(x)\), independent of \(x_i\). Write
\(p_i=\mathbb E f_i\) and let \(v_{ij}\) be the chance of an empty
square in directions \(i,j\). A row of private rank at most one is zero,
one, or an affine halfspace \(b_i+\chi_i(x)\) over the two-element
field, with \(\chi_i\ne0\) and \(\chi_i(e_i)=0\).

## All finite pair-vacancy profiles

Suppose \(n\ge2\). Partition the axes into zero, half and full rows
\(Z,H,F\) according to their respective means \(0,1/2,1\). The
complete set of possible profiles in square-free graphs of private
rank at most one is as follows.

* At most one row is full.
* A pair involving a full row has vacancy zero. Two zero rows have
  vacancy one, and two half rows have vacancy zero.
* A zero/half pair independently has vacancy zero or \(1/2\). The
  sole additional restriction is that if \(H=\{i\}\) and \(F\) is
  empty, at least one of these cross vacancies must be zero.

For a zero row \(j\) and half row \(i\), vacancy is \(1/2\) exactly
when \(\chi_i(e_j)=0\). For two half rows, if either flips across the
other then every square contains an edge. If both are invariant across
the pair, their halfspaces must be disjoint, hence complementary,
so again there is no empty square. A pair of full rows would contain
every square. The single-half exception is just nonconstancy of
\(\chi_i\).

For sufficiency, prescribe the coefficients at the zero directions as
indicated by the desired vacancies. Give each half row coefficient one
at every other half or full direction and coefficient zero at its own
axis. Every such half row is nonconstant by the stated exception.
Every square on two positive rows has a flipping half row unless it
would use two full rows. These choices realize all the prescribed
means and pair vacancies simultaneously.

The exact maximum of \(2p+v\) for ordinary uniform edge and geometric
square densities is \(1+1/n\). Indeed every distinct pair of nonfull
rows has \(p_i+p_j+v_{ij}\le1\), and a pair at a full row has excess
at most \(1/2\). A full row with all other rows half attains equality.
For probabilities \(\pi_i\) on the directions, put
\(p_\pi=\sum_i\pi_i p_i\),
\(v_\pi=\sum_{i\ne j}\pi_i\pi_jv_{ij}\), so a repeated axis
contributes no vacancy. With \(\alpha=\max_i\pi_i\), the exact maximum
of \(2p_\pi+v_\pi\) is \(1+\alpha\). In the absence of a full row,
all off-diagonal excesses and the diagonal terms \(2p_i-1\) are
nonpositive. With full row \(j\), its off-diagonal excess contributes
at most \(\pi_j(1-\pi_j)\) and its diagonal at most \(\pi_j^2\).
Selecting a maximum-weight full row and making every other row half
achieves the bound.

## The entire limiting edge-vacancy region

For ordinary cube densities, the full set of limiting pairs \((p,v)\)
for each fixed private rank \(r\ge1\) is
\[
     0\le p\le\tfrac12,\qquad (1-2p)^2\le v\le1-2p .
\]
It is also the complete region for the direction-dependent ordered
count class and for the common ordered count class. The two upper
bounds follow from the respective [parity proof](private_parity_vacancy_price.md)
and [ordered proof](direction_dependent_vacancy_price.md). The universal
lower bound follows by averaging the corner signs \(X_i=2f_i-1\).
For a square-free graph \(\mathbb E X_iX_j=v_{ij}-w_{ij}\), where
\(w_{ij}\) counts squares with exactly two parallel edges. This follows
by checking all corner patterns. Squaring \(\sum_i\pi_i X_i\) and
using Jensen yields \(v_\pi\ge(2p_\pi-1)^2-\sum_i\pi_i^2\).
Both upper and lower inequalities therefore persist in the diffuse
weighted limit for the private-rank class.

Every point is already attained at private rank one. Take fractions
\(q=2p\) half and \(z=1-q\) zero rows. Choose a fraction \(b\) of
the zero/half incidences to have a flipping coefficient. The finite
profile gives \(v\to z^2+qz(1-b)\), which interpolates the two
endpoints. Interior cases have a growing number of half directions,
so the nonconstancy exception disappears. The all-zero and all-half
endpoints follow directly.

There is a separate common ordered realization. At exterior weight \(t\)
and earlier-one count \(k\), the two thresholds are \(bq(t+1)\)
and \(q(t+1)\). Remove sites within distance two of either threshold.
Below the first threshold take the parity rule “\(t\) even”; between
the thresholds take “\(k\) even”; above the second take zero. In a
square with earlier and later marked axes, the later row compares
\((t,k)\) with \((t+1,k+1)\). Two retained entries cannot cross a
threshold, because \(k-a(t+1)\) changes by at most one and the
guard was removed. In either single retained region, one of the two
successive parities is odd. Thus the profile is square-free.
When a threshold coincides with an endpoint the same guards may be
kept. The all-zero case may simply use the empty graph.

For uniform edge sampling, these two random cutoffs disagree on
\(o(1)\) of the edges with the deterministic direction cutoffs at
\(bqn\) and \(qn\): away from a fixed small neighborhood of either
cutoff, the binomial variances give \(k/n-i/(2n)\to0\) and
\(t/n\to1/2\) in probability. The guards also cost \(o(1)\).
In the resulting deterministic three-block comparison, the first
block uses parity of all transverse bits, the second uses earlier-bit
parity, and the last is zero. For a comparison of two active axes the
later row flips across the earlier one. Against a zero row, an active
row has vacancy zero in the first block and \(1/2\) in the second,
apart from the possible constant first axis. The limiting vacancy is
the one displayed above. Editing \(o(1)\) of edges changes vacancy
by \(o(1)\).

## All limiting five-way square histograms at rank one

Let \(s_0,s_1,s_{2a},s_{2p},s_3\) be the limiting fractions of squares
having zero edges, one edge, two adjacent edges, two parallel edges,
and three edges. With \(q\) the half-row fraction, \(z=1-q\) and
parameters \(b,c\in[0,1]\), they are precisely
\[
\begin{aligned}
s_0&=z^2+qz(1-b),\\
s_1&=2qzb+\tfrac12q^2(1-c),\\
s_{2a}&=q^2 c,\\
s_{2p}&=qz(1-b),\\
s_3&=\tfrac12q^2(1-c).
\end{aligned}
\]

Indeed each half/half pair either flips reciprocally, giving two adjacent
edges on every square, or flips only one way, giving one and three
edges equally often. If neither flips, their halfspaces are complementary
and the pair has two parallel edges everywhere. Such pairs form a
matching: a copy of the same halfspace is impossible, and there are
only two phases for a given nonzero character. Their fraction
vanishes, as does that of pairs meeting the possible full row.
The zero/half cases give the first two terms described earlier.
Passing to convergent subsequences of the two empirical fractions
of flips gives the displayed parametrization.

Conversely, put a directed cycle through the growing set of half rows,
orient every remaining half/half pair in at least one direction and
make a fraction \(c+o(1)\) of all half/half pairs reciprocal. Set a
row's coefficient in another half direction equal to its outgoing
arrow bit. This makes every active row nonconstant and forbids full
squares. Set the prescribed fraction of zero/half coefficients to one
independently of the half/half choices. The endpoint fractions \(q=0\)
and \(q=1\) use the same formulas with irrelevant parameters omitted.
