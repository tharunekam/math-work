# Exact surplus for three private probes inside a common four-bit sketch

Suppose every directional indicator of a square-free hypercube graph
is a Boolean function of at most three private linear parities, and
on the even shore all these indicators also factor through a fixed
linear map of rank at most four. Then
\[
              \sum_i(p_i-1/2)_+\le5/4 .
\]
The [eight-cube construction](rank_three_syndrome.md) attains equality.
Its common sketch has rank three. The ten-cube construction below
has 3,200 edges, the exact maximum under the two sketch hypotheses in
dimension ten. This result does not settle the general private-rank-three
problem.

In the even shore of the cube, translating by \(e_i+e_j\) adds
\(a_i+a_j\) to the common sketch for a family of axis labels
\(a_i\in\mathbb F_2^4\). A sketch of dimension less than four may
be enlarged when the shore has dimension at least four. The only
cases that can exceed \(5/4\) below contain at least ten axes.
The quotient is then onto and each row is a mask \(F_i\) on 16
equiprobable points. Its minimal character span has dimension at
most three: every character supporting a row already belongs to
the span of its own three probes. Thus the mask has a nonzero period.
For a five-eighths row there is just one nonzero period, since its two-power
number of periods divides ten. For two high rows \(a_i=a_j\) is
impossible, as their masks would have to be disjoint despite their
sizes. For arbitrary labels the exact pair test is disjointness of
\[
 F_i\cap(F_i+t)\quad\hbox{and}\quad F_j\cap(F_j+t),
 \qquad t=a_i+a_j .
\]

By the [private component bounds](rank_three_components.md), a
surplus exceeding \(5/4\) has no row of density \(7/8\) or greater
and has at most one three-quarter row. It therefore contains either
a three-quarter row plus nine five-eighths rows, or eleven
five-eighths rows. A subset of the high axes can be tested directly
in the same fixed quotient.

For the mixed case translate the axis labels to make the distinguished
label zero, preserving all pair differences. The missing quarter
of its mask is an affine two-plane, as follows from its private rank
bound. Independently translate all masks and linearly relabel both
masks and axes to make this missing plane \(\{0,1,2,3\}\) in binary
integer notation. Its linear stabilizer has 576 matrices, obtained
by choosing the first two basis images as distinct nonzero points of
this plane, then choosing the remaining two to extend to a basis.
These matrices split all \(\binom{15}{9}=5,005\) possible sets of
additional labels into 35 orbits.

For the uniform case the five labels omitted from the quotient have
affine-span dimension three or four. In dimension three their
complement in that three-flat is a triple of distinct points, all
such triples being affinely equivalent over \(\mathbb F_2\). In
dimension four the five points are an affine basis. The two cases
can thus use missing labels \(\{0,1,2,3,4\}\) and
\(\{0,1,2,4,8\}\). Every ten-point mask of private rank three
consists of a full affine hyperplane and the two lifts of its
exceptional quotient point. A simultaneous root translation places
zero in this exceptional pair of the first row. Its possible masks
then have the explicit form \(\{x:\ell(x)=1\}\cup\{0,w\}\) with
\(w,\ell\ne0\) and \(\ell(w)=0\). There are 105 such choices.

The [exact program](rank_three_common_four.js) generates all 840
ten-point masks with a nonzero period and independently checks that
these are exactly the translates of the 105 normalized masks.
For every remaining label it maintains the list of masks compatible
with every row assigned so far. It picks a shortest list, tests each
possible mask, and removes all incompatible masks from other lists.
An empty list proves that branch impossible. No cutoff or heuristic
rejection is used. The mixed instances exhaust in 2,691 calls total.
The two uniform instances exhaust in 22,601 and 23,817 calls, with
no completed assignment. The [receipt](rank_three_common_four.json)
gives every orbit size, the branch counts and the explicit lower
construction. These are finite exhaustive calculations independent
of a Lean checker.

For the ten-cube take the eight old labels \(0,\ldots,7\) and give
the two added directions the same new label \(8\). In the even-shore
sketch \(u\) the new bit is the parity of the new coordinates, equal
there to the parity of the old coordinates. If \(u_{\rm old}\) are
the three low bits, evaluate the original \(i\)-th mask at
\(u_{\rm old}+(u_{\rm new}\,i)\) to retain the original eight-cube
graph on each old facet. Give the two new rows complementary
indicators of \(u_{\rm new}\). They have disjoint one-sets for their
mutual zero shift, and their parallel flags vanish against all old
directions. The strengths in units of \(1/16\) are
\(14,10,10,10,10,10,10,10,8,8\), giving 3,200 retained edges.
