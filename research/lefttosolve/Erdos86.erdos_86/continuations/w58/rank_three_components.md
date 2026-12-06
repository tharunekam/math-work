# Rank-three private parity rows have total surplus at most seven quarters

Let \(p_i\) be the density of the \(i\)-direction in a square-free
subgraph of a Boolean cube. Suppose the indicator of each incident edge at
a vertex is a Boolean function of at most three binary linear forms. These
forms can depend on the direction. Then
\[
  \sum_i (p_i-1/2)_+ \le 7/4.
\]
Together with the [eight-dimensional construction](rank_three_syndrome.md)
this places the eventual private-rank-three surplus \(C_3\) between \(5/4\)
and \(7/4\).

## The only two remaining profiles

We recall the short reduction. On two positive-surplus rows every square
is covered. Indeed a double absence in a high row forces its occupied
parallel-pair probability to be at least one half. For a nontrivial
translation in a quotient of size at most eight, a double-absence event
has mass at least \(1/4\), and the occupied-pair mass exceeds it by
\(2p_i-1\ge1/4\). For a trivial translation the occupied-pair mass is
\(p_i>1/2\). An empty square would give two disjoint occupied-pair events
of mass at least one half that both miss some points. Coverage follows.

Write \(X_i\in\{-1,1\}\) for the sign of the incident edge. The mean
\(X_iX_j\) over the four corners of a covered square-free face is zero,
except for the two-parallel-edge pattern, where it is \(-1\). Jensen with
weights \(2p_i-1\) therefore gives
\[
  \sum_{p_i>1/2}[8(p_i-1/2)]^2 \le 16 .
\]
The positive summands are squares of positive integers. Surplus greater
than \(7/4\) must be \(15/8\) or \(2\), with respectively 15 or 16 rows
all of density \(5/8\). If additional axes occur, first apply the argument
below to exclude 16-row surplus two. A restriction to the selected axes
averages to their original surplus. Thus in the greatest remaining case
there is a restriction having at least that surplus, and it has exactly
the claimed profile by the same integer bound. We work on \(Q_N\), where
\(N=16\) or \(15\), in that order.

Put \(T=\sum_i X_i\). For \(N=16\), Jensen and the pair bound give
\(T=4\) everywhere. For \(N=15\), \(\mathbb E T=15/4\),
\(\mathbb E T^2\le15\), and the odd-valued \(T\) obeys
\((T-3)(T-5)\ge0\). The expected value of this polynomial is at most
zero, hence \(T\in\{3,5\}\), with \(\Pr(T=5)=3/8\). In both cases
equality forces every distinct pair correlation to vanish. Thus there
are no two-parallel-edge faces.

## Exceptional cosets of the actual incident rows

Use the ambient vertex space \(\mathbb F_2^N\). Let \(V_i\) be the
minimal character span of the row at \(i\), so all its characters vanish
on the \(i\)-th coordinate vector \(e_i\). Its dimension is three
because its density is \(5/8\). Three missing points in a three-bit
quotient lie in an affine plane. Its opposite plane is entirely occupied
and the original plane contains a single exceptional occupied point.
Let \(E_i\) be the pullback of the exceptional point, an affine
codimension-three coset, and let \(\ell_i\in V_i\) be the nonzero
character distinguishing the two plane halves. Write
\[
 S_i=\{j:\ell_i(e_j)=0\},\qquad d_i=|S_i|-1.
\]

Every \(e_j,\ j\ne i\), evaluates nontrivially on \(V_i\). Otherwise
the \(i\)-row is constant across the \(j\)-direction. On the positive
mass of occupied parallel \(j\)-pairs, its two \(i\)-edges would both
be missing, a forbidden two-parallel-edge face. In particular all the
\(V_i\) are distinct.

Orient \(i\to j\) when \(j\in S_i\setminus\{i\}\). Let \(O_i\) denote
the occupied parallel \(i\)-pair against a fixed \(j\). If \(i\to j\),
the translation preserves the full plane and moves the exceptional
point, so \(O_i\) equals the full plane. On the opposite plane, the
one-occupied-edge event is precisely
\(E_i\cup(E_i+e_j)\), of mass \(1/4\); the remaining mass \(1/4\)
there is a double absence. If \(i\not\to j\), translation interchanges
the two planes and \(O_i=E_i\cup(E_i+e_j)\), also of mass \(1/4\).
Two reciprocal arcs would make \(O_i,O_j\) disjoint halves partitioning
all roots, placing the double absences of either row in the other
occupied-pair half, which is forbidden. The orientation is simple.

For an arc \(i\to j\), \(O_j\) can meet neither \(O_i\) nor the
double-absence part of the \(i\)-row. By its mass it must be exactly
\[
 E_i\cup(E_i+e_j)= E_j\cup(E_j+e_i).
\]
This is the equality of two affine codimension-two flats in the *full*
vertex space. Their common annihilator \(P\) is contained in
\(V_i\cap V_j\); distinctness gives \(P=V_i\cap V_j\). Their exceptional
cosets induce the same affine constraints on \(P\) and therefore meet
in a codimension-four coset. For a pair with neither arc, the disjoint
occupied-pair events contain \(E_i,E_j\), respectively. Consequently
the underlying graph on the direction labels is exactly the
intersection graph of the exceptional cosets.

The ambient character \(\ell_i\) has support \([N]\setminus S_i\).
Its coefficient in its own row is of magnitude \(3/8\) and has the
preferred sign of the full plane. Each other row \(j\in S_i\)
has the opposite coefficient of magnitude \(1/8\). Indeed the
exceptional \(j\)-point lies in the other \(\ell_i\)-half by the displayed
flat equality, and \(\ell_i\ne\ell_j\) since the latter evaluates
nontrivially at \(e_i\). The full \(j\)-plane contributes zero at
\(\ell_i\). Every remaining row ignores its own coordinate in the
support of \(\ell_i\), so contributes zero. The characters \(\ell_i\)
are distinct, since equal \(S_i,S_j\) would give reciprocal arcs.
Thus for \(N=16\), constant degree yields \(d_i=3\) for every \(i\).
For \(N=15\), the degree is \(9+1_{\{T=5\}}\); Parseval gives
\[
                 \sum_i(3-d_i)^2\le 64(3/8)(5/8)=15 .
\]

## The row spaces on a connected component

A two-dimensional subspace \(P\) that is the intersection of one
adjacent pair can belong to no third row space. To prove this, write
\(B=\{i:P\subseteq V_i\}\). Every coordinate in \(B\) vanishes on
\(P\). For each \(i\in B\), all other coordinates of \(B\) have the
same nonzero evaluation on \(V_i\): this is the unique nonzero
functional vanishing on its hyperplane \(P\). Hence \(i\) points to
every other member of \(B\) or to none. There is an arc in \(B\), so
one member is a source to all, and no second source is possible.
Every other member's exceptional coset meets that of the source and
thus has the same restriction on \(P\). Distinct row spaces in \(B\)
intersect exactly in \(P\), so every pair of these exceptional cosets
meets. Two different nonsources would therefore be adjacent, which
is impossible. This proves \(|B|=2\).

Fix a vertex \(j\) of the intersection graph. For each neighbor \(i\),
the intersection \(E_i\cap E_j\) cuts an affine hyperplane in \(E_j\),
with nonzero character in the one-dimensional quotient
\((V_i+V_j)/V_j\). If the quotients of two neighbors \(i,k\) are
different lines, their two hyperplanes in \(E_j\) meet, so \(i,k\)
are adjacent. But their two-dimensional intersection \(V_i\cap V_k\)
then lies in \(V_j\), because the respective images in the quotient
by \(V_j\) are distinct lines. This contradicts the preceding
two-space result. Thus all neighbors of \(j\) have the same
four-dimensional span with \(V_j\). On an edge both endpoints give
the same span, so every connected component with an edge has a single
four-space \(H_C\) containing its row spaces.

If the intersection graph is connected, each ambient coordinate induces
a nonzero evaluation in \(H_C^*\), since another row space detects it.
The evaluations are distinct because \(V_i\) vanishes at its own
coordinate and detects every other one. This excludes \(N=16\).
For \(N=15\) the evaluations exhaust the fifteen nonzero vectors of
\(H_C^*\), so each nonzero \(\ell_i\) vanishes at precisely seven of
them. This would give \(d_i=6\) for all \(i\), violating the variance
bound.

In the disconnected case each component has at most eight vertices.
Indeed its distinct characters \(\ell_i\) all evaluate to one at
any outside coordinate, since there is no outgoing arc to that axis.
There are at most eight such characters in \(H_C\). Singletons satisfy
the size bound directly.

There cannot be two components of size at least five. In each such
component the \(\ell_i\) span \(H_C\), because a space of dimension
at most three has at most four characters taking value one at a
specified coordinate. Thus all outside coordinates evaluate identically
on \(H_C\). Given \(i\in C\) facing axis \(j\) in a different component,
the flag \(O_i\) is an affine codimension-two flat whose characters
vanish at \(e_j\), hence at all outside axes. The flag therefore
depends only on the coordinates in \(C\). If the other component
also has size at least five, its flag depends only on those disjoint
coordinates. Both flags have positive probability and so meet by
independence of coordinate sets in the ambient cube. This contradicts
square-freeness.

At least \(N-8\) vertices now lie in components of size at most four.
In each such component the mean outdegree is at most \(3/2\), by
counting unordered pairs. This contradicts constant outdegree three
for \(N=16\). For \(N=15\), Jensen on these components gives
\(\sum_i(3-d_i)^2\ge 7(3/2)^2>15\), again a contradiction.
Both profiles are excluded.

## A quarter-density complement limits the surplus to three halves

If a \(3/4\) row occurs, the total surplus is at most \(3/2\). By
the integer-square bound and the just-proved \(7/4\) endpoint, the
only larger profiles compatible with such a row have one \(3/4\)
row \(q\) and \(s=12\) or \(11\) rows of density \(5/8\).
Averaging over coordinates outside these \(s+1\) selected axes
gives a face with at least the original sum of surpluses. On 13
axes the only profile reaching \(14/8\) is one \(3/4\) and twelve
\(5/8\); on 12 axes the only profile reaching \(13/8\) is one
\(3/4\) and eleven \(5/8\). These statements follow by counting
the positive integers in the same square budget. Thus it suffices
to consider a cube on exactly those selected axes. The location
of the quarter row is allowed to change in the restriction.

Write \(Y=2X_q+\sum_{i=1}^s X_i\). Its mean is \((s+4)/4\) and
its second moment is at most \(s+4\). For \(s=12\) equality gives
constant \(Y=4\). For \(s=11\), the odd integer argument with
\((Y-3)(Y-5)\) gives the same two-valued law as above. Every pair
correlation vanishes and there are no two-parallel-edge faces.

The missing quarter of row \(q\) is an affine codimension-two
flat. Its shift against each \(i\) is nontrivial, since otherwise
the positive occupied-pair mass of row \(i\) would force a
two-parallel-edge face. Thus the occupied flag of \(q\) against
\(i\) is an affine halfspace with a nonzero character
\(\chi_i\in V_q\) that vanishes on \(e_i,e_q\). Row \(i\)'s plane
character satisfies \(\ell_i(e_q)=1\); if it vanished, the occupied
\(i\)-flag and the occupied \(q\)-flag would be complementary halves
and the double absence of \(i\) would give parallel edges. The
disjoint occupied \(i\)-line must have \(\chi_i\) in its annihilator.

Define the exceptional-coset graph among the \(s\) five-eighths
rows as before. Its row-space proof applies directly, and the
distinct \(\ell_i\) all evaluate to one at \(e_q\). Hence the
quarter row contributes zero at each \(\ell_i\) in the Fourier
expansion of the weighted retained-row count \(2\,1_q+\sum_i1_i\).
The previous computation gives \(\sum_i(3-d_i)^2=0\) or \(\le15\),
respectively.

Each component \(C\) has at most eight vertices since its distinct
characters \(\ell_i\) evaluate to one at \(e_q\). If \(|C|\ge5\),
they span the component four-space \(H_C\). Every outside coordinate
therefore has the same evaluation on \(H_C\) as \(e_q\). Each
\(\chi_i,\ i\in C\), belongs to \(H_C\) and vanishes on these
outside coordinates. They cannot all coincide: their common value
would vanish on every \(i\in C\) as well, and hence on the entire
cube. Two distinct such characters span \(V_q\) and are supported
on \(C\). Then \(q\)'s shift into an outside five-eighths direction
is trivial; such a direction exists because \(s>8\). This
contradicts the nontrivial shift proved above. Thus every component
has size at most four. Jensen now gives a sum of squares at least
\(11(3/2)^2>15\), a contradiction in both cases.

If a \(7/8\) or full row occurs, the previously proved branch bounds
are \(5/4\) or \(1/2\), respectively. Consequently any graph attaining
the remaining \(7/4\) endpoint must have fourteen positive-surplus
directions, all of density \(5/8\).

## Two quarter rows and the exact nine-dimensional optimum

With two \(3/4\) rows the total surplus is at most \(5/4\). Three
such rows allow at most one additional positive row by the earlier
[three-quarter argument](rank_three_syndrome.md). With exactly two,
the only profiles of total surplus above \(5/4\) have seven or eight
five-eighths rows and no remaining positive directions. Work directly
in the original ambient cube with these selected rows. The weighted
sum \(Y=2X_q+2X_{q'}+\sum_i X_i\) has second moment bounded by
\(s+8\) and mean \((s+8)/4\). For \(s=7,8\) the same odd/constant
argument gives zero correlations and
\(\sum_i(3-d_i)^2\le15\) or \(=0\), respectively. The Fourier
calculation is unchanged since both quarter rows have zero coefficient
at every \(\ell_i\). Distinct main characters remain distinct on the
selected labels.

The following comparison uses only the selected directions and applies in the full ambient cube.

For the two quarter rows let \(a\) be the common character of the
complementary occupied halfspaces for their pair. It vanishes at the
two quarter directions. Every other high axis evaluates to one at
\(a\): if its marked shift preserved the two halves, it could occupy
at most half the edges in each half, since one of the two quarter
rows is full there. The half-flag character \(\chi_i\) of \(q\) against
any five-eighths axis \(i\) is therefore different from \(a\), and
satisfies \(\chi_i(e_{q'})=1\). In fact the nontrivial shift
\(e_{q'}\) on \(V_q\) is annihilated by \(a\) alone.

Now on any five-eighths component \(C\) of size at least five,
the main characters span \(H_C\) as before, so \(e_q,e_{q'}\)
have the same evaluation there. Yet \(\chi_i\in H_C\) vanishes on
\(e_q\) and is one on \(e_{q'}\), a contradiction. Every component
therefore has size at most four. For at least seven five-eighths
vertices Jensen gives \(7(3/2)^2>15\), excluding both profiles.
This argument uses only the selected directions and works in any
ambient dimension.

In dimension nine a surplus above \(5/4\) needs either two quarter
rows, or a row of density at least \(7/8\), by the square budget and
the number of directions: at most one quarter row and eight
five-eighths rows give at most \(10/8\). The larger single row also
obeys \(5/4\) by the sharp earlier branch. Conversely, parity padding
the eight-dimensional construction realizes \(5/4\) in dimension
nine. The exact maximum edge count in \(Q_9\) for this row class is
\[
      2^8\,(9/2+5/4)=1,472 .
\]
