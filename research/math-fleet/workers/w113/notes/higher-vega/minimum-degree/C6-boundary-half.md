# Six-slot obstructions at minimum degree one third

Let a finite triangle-free graph have minimum degree at least n/3. Suppose six
landmark positions violate the requirement that three have a common neighbor
and that their slot graph is a six-cycle. The six vertices are distinct:
a repeated position would give equal neighborhoods in the slot graph, and
the six-cycle has none. Double counting the six landmark degrees shows that
every vertex meets exactly two landmarks, that each landmark has degree n/3,
and that the two labels at any vertex are nonadjacent on the cycle.

## The nine classes

Write the three even landmarks E_i and their three opposite odd landmarks O_i,
with i in {0,1,2}. Class A_i sees the two even landmarks other than E_i.
Class B_i sees the two odd landmarks other than O_i. Class X_i sees E_i and
O_i. Two adjacent vertices must have disjoint landmark sets. This allows
only all A_i–B_j, the six vertical pairs A_i–X_i and B_i–X_i, and the three
pairs among the X classes. Every individual class is independent.

Use normalized vertex counts, so the whole vertex set has mass one. The
equations for E_i and O_i show that mass(A_i)−mass(B_i) equals the same
difference of total A and total B masses, for all three i. Summing gives
zero. Put mass(A_i)=mass(B_i)=t_i, s=sum_i t_i, h=1/3−s. Then
mass(X_i)=x_i=t_i+h. The possible neighbors of a vertex in a class of mass
p have total mass 1/3+p, so each such vertex misses at most p allowed mass.
For a maximal triangle-free graph the off-diagonal A_i–B_j are complete,
since those allowed endpoints have no possible common-neighbor class.

## A sparse half throughout the balanced region

Suppose the three t_i are equal to t and 1/9 ≤ t ≤ 1/6. All x_i are then
equal to x=1/3−2t. Every such graph has a fractional half with unordered
energy at most 199/10000, and rounding yields an ordinary floor(n/2)-set
with at most this fraction times n² edges. Either parity class is already
an independent half at x=0, so take x>0 below. No assumption on the edge
densities within the nine allowed classes is needed.

Let v_i be the mean of the two edge densities in A_i–X_i and B_i–X_i,
and let b be the largest sum v_j+v_k over distinct j,k. Denote the density
in A_i–B_i by d_i. The triangle obstruction on (A_i,B_i,X_i) gives
d_i+2v_i≤2 by sampling one vertex from each class.

1. Some pair of the three X classes has density less than 5/8. This follows
   from the tripartite triangle density theorem of Bondy, Shen, Thomassé and
   Thomassen, whose exact threshold is (sqrt(5)−1)/2. Choose all A or all B,
   uniformly between these two choices. Add a full class and half a class
   from this sparse X pair, using the full one at the smaller v. The mass
   is 3t+3x/2=1/2. Some choice has energy at most
   A=(3/4)t x b+(5/16)x².
2. Choose j,k attaining b and let i be the other index. Take X_i, all of
   A_j and A_k, and mass 1/12 uniformly from each of B_j and B_k. This fits
   the capacities. Only two off-diagonal pairs and the two matching diagonals
   may contribute. Their weighted sum is at most
   t(2+d_j+d_k)/12 ≤ B=t(3−b)/6.
3. For each of j,k pick a vertex in its X class maximizing the total mass of
   its neighbors in its own A and B classes. The chosen two independent
   neighborhoods, restricted to their two matching A,B classes, total at least
   T=2tb by averaging. They provide four allowable parts of mass at most t,
   with no matching diagonal edges. Take X_i as an isolated part; another
   mass M=1/6+2t must be taken from the four A,B classes. If there is too
   little retained mass, fill using arbitrary vertices from those four
   classes. The possible matching-diagonal edges gained cost at most t per
   unit of extra mass. For the off-diagonal pairs there are only two disjoint
   bipartite graphs. If the two pair totals are u and M−u, the energy is at
   most [u²+(M−u)²]/4. The interval M−2t≤u≤2t gives the bound
   t²+(M−2t)²/4=t²+1/144. Thus
   C=t²+1/144+t max(0,M−T) always bounds a feasible half.
4. When T≥M no additions are needed. Write T' for the actual sum of the four
   selected neighborhoods, and L for the largest of their individual masses.
   The two matching diagonals have no edges. The original two cross products
   total at most L²+(T'−2L)²/4, since neither pair's total exceeds 2L and
   T'≥M≥3t≥2L. Remove the excess T'−M from the part paired with the largest
   part. This is legal: every part has mass at least T'−3t≥T'−M.
   Applying this removal to the complete bipartite upper bound on the two
   cross pairs reduces that bound by L(T'−M), even when the actual pairs
   are incomplete. The resulting bound is convex as a function of L on
   [T'/4,t]. Its endpoint expressions are T'(2M−T')/8 and
   2t²+tM−2tT'+T'²/4. Both are decreasing on M≤T'≤4t. Substituting the
   known lower bound T gives the additional upper bound
   E=max(T(2M−T)/8,2t²+tM−2tT+T²/4).

The rational interval replay subdivides the closed rectangle
[1/9,1/6]×[0,2] in (t,b), verifying that one of A,B,C or the applicable E
is at most 199/10000 throughout each subrectangle. At the equal-nine-type
point t=x=1/9 a shorter argument gives 283/14256. In units of 1/81, the
first and third bounds become 3b/4+5/16 and
25/16+max(0,7/2−2b). Their intersection is at b=19/11.

For ordinary vertices, turn a fractional half into an integral floor half
by transfers between fractional coordinates: along any such transfer the
energy has nonpositive quadratic coefficient. Choose the cheaper endpoint
until at most one fraction remains; remove the leftover fractional vertex.

The tripartite density result is in A. Bondy, J. Shen, S. Thomassé and
C. Thomassen, *Density conditions for triangles in multipartite graphs*.
https://perso.ens-lyon.fr/stephan.thomasse/liste/triangle.pdf

## An asymmetric region

No equality among the t_i is needed if s≥19/50 and each t_i≤1/6. Set
r=1/2−s, so all x_i≤r and sum x_i=2r. Take all A plus total X mass r.
For any individual choices y_i≤x_i of sum r, upper-bound all allowed edges
as complete. This gives sum(t_i y_i)+sum_{i<j}y_i y_j. In terms of
z_i=x_i−y_i it equals (sum x_i²−sum z_i²+r²)/2−hr.
Order x as a≥b≥c and leave the r units of z first in the largest class,
then in the second: z=(a,r−a,0). The upper bound is r(2r−a)−bc−hr.
Since 2r/3≤a≤r and bc≥2a(r−a), it is at most the maximum of
2r²−3ar+2a²−hr on that interval. By convexity this is at most
r(r−h)=r/6≤1/50. The strict version holds if s>19/50.

## Triangle-free type quotients at arbitrary masses

If each of the four possible type triangles (A_i,B_i,X_i) and
(X_0,X_1,X_2) lacks an entire class pair, delete one such pair in each.
All 81 possible nine-vertex quotient graphs have explicit homomorphisms to
the original thirteen-vertex Vega graph. Therefore the unrestricted
Vega13 sparse-half theorem applies by pullback to every physical weighting.
In a maximal triangle-free graph each X_i is nonempty because its two
opposite landmarks need a common neighbor. This forces both vertical
pairs to have edges, so the condition there means all three A_i–B_i
are absent and one X-pair is absent.

Run `python verify_c6_boundaries.py` for every quotient map and the rational
balanced-region certificate. The case of general unequal t_i with all four
type triangles represented remains outside these arguments.

## Full-dimensional perturbations of balanced profiles

When s/3 is between 1/9 and 1/6, rescale each of the nine vertex classes uniformly
to the balanced masses t=s/3 and x=1/3−2t. All literal original edge densities
are preserved. If a required class has zero original mass, it may instead be
filled on an auxiliary isolated vertex of that type: the balanced half proof
only requires the stated allowed-edge pattern. The original and rebalanced
weightings on this enlarged graph are at L1 distance
3 times the sum of |t_i−s/3|. The sparse-half minimum changes by at most
one fourth of this L1 distance: clip an old half to its new capacities, then
refill its lost mass, at most half the L1 distance, while every neighbor sum
of the growing half is at most 1/2. Thus the balanced bound implies the
original, fully asymmetric sufficient condition

    sum_i |t_i−s/3| ≤ 1/7500,   1/3 ≤ s ≤ 1/2.

Indeed 199/10000 + (3/4)(1/7500)=1/50. Strictly smaller deviations give
strictly sparse halves.

## Biregular X-pairs force a strict half at all profiles

Assume each of the three pairs X_i–X_j has some edge and is biregular:
in either part the fraction of the other part seen by a vertex is constant.
Write this common pair density q_ij. The remaining allowed pairs may be
arbitrarily heterogeneous. The capacities here are normalized actual
vertex masses, or finite positive class weights with weighted biregularity.

For an edge from X_j to X_k its two endpoints have disjoint neighborhoods
in X_i, hence q_ij+q_ik≤1. If v_i denotes the mean of the two vertical
densities incident with X_i, averaging the degree floor on X_i gives
2t_i v_i + sum_{j≠i} x_j q_ij ≥ 1/3. Sum all three inequalities. Their
left side is at most 2s+sum x_i=1, so equality holds throughout. All
vertical pairs are complete and q_ij+q_ik=1 for each i, hence q_ij=1/2
for all three pairs. Individual degree equality now gives
2t_i+(x_j+x_k)/2=1/3, i.e. 3t_i=s. Every matching A_i–B_i must be
empty because X_i is nonempty and complete to both.

The graph on the X classes is a six-cycle blow-up. Take a vertex of X_0
and its two half-neighborhoods Y_1,Y_2 in the other X classes. Every member
of Y_1 must see exactly X_2 minus Y_2, and the analogous claim holds
for Y_2. The two resulting complete bipartite rectangles already fill
the required degrees of all of X_1 and X_2 into one another. Every vertex
of X_0 must therefore see exactly one of the two halves of X_1 and the
corresponding half of X_2. Biregularity into X_0 gives the two types there
equal mass. The six X parts form a six-cycle with the two parts derived
from each X_i opposite on it.

Consequently the weighted graph maps to two six-cycles linked by three
copies of K_{2,2}, each joining one opposite pair to its counterpart.
The six A/B masses are a=s/3 and the six split X masses are b=x_i/2,
with a+b=1/6. Put p=max(a,b) and q=min(a,b).

* Take one alternating triple on each six-cycle. The resulting half
  induces at most one edge per linked opposite pair, giving cost 3ab.
* Select both vertices of one opposite pair in the lighter cycle. In the
  heavier cycle the four vertices in the two other pairs induce exactly a
  matching and have no neighbors in the selected light pair. Take one
  endpoint of each matching edge at full mass p, then take total 1/6
  on the other two endpoints. This fits because 2p≥1/6 and gives total
  half mass 2q+2p+1/6=1/2. Its energy is at most p/6.

The minimum of 3p(1/6−p) and p/6 is at most 1/54 on 1/12≤p≤1/6:
the line increases to that value at p=1/9 and the quadratic decreases
from there. In particular this entire biregular family is strictly sparse,
even when s<1/3.
