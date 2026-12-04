# Positive defect and its removal in the Q5 witness product

Let the outer graph be any regular positive odd-face signing on Q_m,
with signed degree `lambda=sqrt(m)>0`. The product of this signing with
the specified Q5 witness is square-free and has

\[
\rho=\frac12+\frac{11+3\lambda}{16(m+4)},\qquad
D=2^{m-1}(\lambda-3).
\]

At m=16 its defect is positive. An explicit replacement in one entire
horizontal direction preserves the edge count and changes the defect
to `-2^m` for every m. When lambda>1 it decreases degree energy. A
single-star replacement also increases edge count by `lambda-1`.
These facts resolve the normalization status of this product.

## The base graphs and signs

The source is `../geodesics/joint-flow-milp-q5-positive-Q0.json`, with
SHA256 `f45cc26d7d7c3f79ecf29952d3137fed68345a107b3109f7a1c14fc2a313c819`.
Split its five-bit vertex labels according to bit zero and delete that
bit, so the new four-bit coordinate is the original label divided by
two and rounded down. Write H_0 and H_1 for the resulting two Q4
facets. Let S be the sites of the original retained direction-zero
edges, and let C be their complement in Q4. The data give

\[
\begin{aligned}
S&=\{3,4,6,7,8,9,10,11,12,13,15\},\\
C&=\{0,1,2,5,14\},\\
e(H_0)&=21,\qquad e(H_1)=22,\\
D(H_0)&=-2,\qquad D(H_1)=-1.
\end{aligned}
\]

Here D counts empty faces minus faces with two opposite retained edges.
The common-edge graph `L=H_0 intersect H_1` has twelve edges, each
crossing from S to C. The only cube edge missing from both facets is
`{0,1}`, whose two endpoints lie in C. Direct face counts in H_0 give
one singleton, five adjacent pairs, two opposite pairs, and sixteen
three-edge faces. H_1 has five adjacent pairs, one opposite pair, and
eighteen three-edge faces.

Set `tau(x)=+1` on S and `tau(x)=-1` on C. The product vertices are
`(x,y)` with x in Q4 and y in Q_m. Use horizontal graph H_p on the
layer y, where p is the parity of y. An outer edge in direction a has
sign `tau(x) sigma_a(y)`. Positive signs denote retained edges.

## Face accounting

Horizontal faces lie in one square-free H_p. Outer faces have odd sign
product because all four signs receive the same factor tau(x).

For a mixed face, consider its base edge. If that edge belongs to L,
both horizontal edges are retained and the outer edges have opposite
signs. The face has three retained edges. If the base edge belongs to
exactly one horizontal graph, the face has one horizontal edge. Any
other retained edges are outer edges, and a two-edge face of this type
has adjacent retained edges. All of these cases contribute zero to D.

The remaining base edge is `{0,1}`. It has no horizontal edge in the
mixed face and both endpoints have tau=-1. For an outer edge of sign
sigma=+1, the face is empty. For sigma=-1, it has exactly two opposite
outer edges. Its contribution to D is therefore sigma. This also
exhausts the proof that every mixed face is square-free.

Summing the signed degrees of the outer graph gives the signed edge
sum `lambda 2^(m-1)`. Half the layers of each parity give the horizontal
defect `2^(m-1)(-2-1)`. Pure outer faces have zero defect. Hence

\[
D=2^{m-1}(\lambda-3).
\]

The number of horizontal edges is `43*2^(m-1)`. At an S site the outer
degree is `(m+lambda)/2`, and at a C site it is `(m-lambda)/2`.
There are eleven and five such sites, respectively. Thus the total
edge count and ambient edge count are

\[
e=(16m+86+6\lambda)2^{m-2},\qquad
e(Q_{m+4})=16(m+4)2^{m-1}.
\]

Their ratio gives the density displayed above.

## A full horizontal direction lowers energy

Keep all even-y layers as they are. In every odd-y layer, remove the
horizontal edge `{2,3}` and add `{0,1}`. Both belong to horizontal
coordinate zero. Every possibly affected square through the new edge
is safe for the following reasons.

| Other direction | Edge preventing a full face |
| --- | --- |
| Horizontal bit 1 | The exchange removes `{2,3}` |
| Horizontal bit 2 | `{1,5}` is missing from H_1 |
| Horizontal bit 3 | `{8,9}` is missing from H_1 |
| Any outer bit | The parallel `{0,1}` edge in even H_0 is missing |

Thus the complete operation is one legal full-direction replacement.
It preserves the edge count in every layer. At base vertices `0,1,2,3`,
the H_1 degrees are `3,2,3,3`, and their tau signs are `-,-,-,+`.
Writing d_x for the original total degree in an odd layer, the energy
change in that layer equals

\[
(2d_0+1)+(2d_1+1)+(-2d_2+1)+(-2d_3+1)
=2-2\lambda.
\]

Different layers change disjoint vertices. For an edge-preserving
change in a square-free cube graph, `Delta D=Delta E/2`, where
`E=sum_v d(v)^2`. This follows immediately by summing the face identity
`D=number of faces-(n-1)e+sum_v binom(d(v),2)`. Consequently

\[
\Delta E=2^m(1-\lambda),\qquad
D_{\rm new}=2^{m-1}(\lambda-3)+2^{m-1}(1-\lambda)=-2^m.
\]

The companion finite computation at m=4 gives 648 edges, energy 6768,
and defect -8 before the move. Afterwards it has the same edge count,
energy 6752, and defect -16. The argument above also applies directly
at m=16 without materializing Q20.

## Single-star replacements

At `x=1` in an odd-y layer there is an edge-preserving single-star
exchange. Remove `{1,3}` and add `{1,0}`, keeping the horizontal edge
`{1,9}` and all outer edges. The only possibly full horizontal face
using both new star directions has missing `{8,9}`. Mixed faces through
the new edge again have the missing parallel edge in H_0. The removed
neighbor 3 and added neighbor 0 have equal horizontal degree three and
opposite tau signs. Thus this single-star energy change equals
`2(1-lambda)`.

The geodesics worker found a stronger exchange at `x=0` in an even-y
layer. Remove the two current horizontal directions to 4 and 8, keep
only the new horizontal edge to 1, and switch the entire outer star to
its previous complement. Odd curvature makes that complementary outer
star legal. A root pair with two previously omitted directions had
opposite away signs, so it still cannot form a full outer square.
Mixed squares through the new horizontal edge have their other
horizontal edge missing from H_1. As x lies in C, the outer star grows
from `(m-lambda)/2` to `(m+lambda)/2`. The net gain is `lambda-1`
edges, proving failure of star cardinality optimality when lambda>1.

## A necessary condition for other fixed-base products

The same observation applies to any k-dimensional base of this form.
At a site with tau=-1 and horizontal degree h, drop all horizontal
star edges and take the previously omitted outer directions. Mixed
faces through that center then have at most one horizontal edge, and
odd outer curvature again ensures the outer star is legal. This star
replacement gains exactly `lambda-h` edges. A product in which every
star has maximum cardinality must therefore satisfy

\[
h\ge\lambda
\]

at every negative base site in both parity facets. Since `h<=k`, a
fixed base with a negative site cannot retain star cardinality
optimality for `lambda>k`.

The formulas above are ordinary exact arguments. A general implication
from simultaneous star and direction optimality to `D<=0` remains open.
