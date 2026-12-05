# Joint physical row tests from the orientation double cover

MO-364725, W112 generation 2. These are ordinary mathematical results on top-chain coefficients of the original target. The application is the representative-row step of FrustrationTwo.md, where a single physical facet must make several even columns zero and several odd columns units. No Lean proof of the unrestricted original is claimed.

## A sharp cubical cohomology count

Use the unit cubical grid on integer lattice vectors of any finite rank a. For an integer L≥1 take the cubical subcomplex of cells avoiding the open box (−L,L)^a: every such whole cell has one signed coordinate everywhere at least L. Its free antipodal quotient has double-cover class u in mod-two H¹. If a binary cubical p-cycle pairs nontrivially with u^p, it has at least
`(p+1)(2L)^p`
occupied physical cube orbits. For a≥p+1 this is sharp, as witnessed by the boundary of [−L,L]^(p+1) in any coordinate subspace modulo antipodes. Its top class pairs to one on the coordinate RP^p.

First set L=1. Clip each coordinate at −1 and 1, a cellular equivariant map that takes each old unit cube to a cube of the same or lower dimension. It does not increase the binary support or change the pulled-back double-cover class. Each surviving p-cube has a nonempty fixed signed support S plus p distinct optional signed coordinates. Its nested-support triangulation consists of p! simplices, one for each order of insertion of those coordinates. These triangulations agree on common faces and are antipodal. Order each simplex by support size for the Alexander–Whitney cup calculation.

Choose a uniformly random ordering of the a coordinate names and independent fair signs for all of them. Label a nonempty signed support by the sign of its highest-priority coordinate, multiplied by that coordinate's fresh random sign. This is an odd labeling. In the quotient, disagreement between the two labels along a lifted edge is a 1-cocycle representing u: labels choose the preferred lift at each vertex, and agreement records whether an edge lift connects preferred lifts. The Alexander–Whitney pth power evaluates to one on a chain simplex precisely when all p consecutive edge labels disagree. For a specified insertion order, this requires each new coordinate to outrank every previously present one. Its probability is |S|!/(|S|+p)!. Conditioned on this event the p+1 leading signed labels are independent fresh signs, and alternate with probability 2^(−p). Thus the expected number of contributing simplices in this cube is
`p! |S|! / ((|S|+p)! 2^p) ≤ 1/((p+1)2^p)`.
The parity of the number of contributing simplices on a detecting cycle is odd for every such labeling, so its expected value is at least one. This proves the lower bound.

For general L independently choose for each coordinate an integer t_i uniform in {1,…,L}. Map integer x in that coordinate to its sign if |x|≥t_i and to zero otherwise, extending linearly on unit edges. This is a cellular odd cubical map to the L=1 shell. Each input cell has a coordinate of fixed sign with absolute value at least L throughout, ensuring every image cell belongs to the shell. A p-cube survives in dimension p only when each of its p changing coordinates crosses its chosen threshold; this has probability at most L^(−p). Every resulting cycle still pairs to one, hence has at least (p+1)2^p cubes. Its expected size is at most L^(−p) times the original size. The equatorial boundary contains exactly (p+1)(2L)^p top cube orbits, giving equality.

The proof uses the ordinary projective-space double cover, its mod-two cup powers, and the Alexander–Whitney formula. The count is for the physical **centered unit grid with an excluded open box**. The hemicubic code literature uses a different cubulation, with the unsubdivided binary hypercube and distances depending on both ambient and chain dimensions. For that comparison see Leverrier, Londe and Zémor, *Towards local testability for quantum coding*, https://arxiv.org/abs/1911.03069. No novelty claim about all cubical systolic bounds is needed here.

## Application to physical target surfaces

Let P be a connected closed triangulated surface with w₁(P)² evaluating nontrivially on its mod-two fundamental class, equivalently a surface of odd nonorientable genus. Fix orientations at the physical triangles and any finite collection of integral top chains w_i. Write w(r) for their vector at triangle r. Across a physical edge e, after the standard orientation transport, the lattice displacement between the two incident values has ℓ¹ norm Σ_i|∂w_i(e)|. The signed vectors are an odd labeling on the orientation double cover of the dual vertices.

Suppose every such edge displacement is zero or a single unit step. Each dual polygon around a physical vertex lifts to a closed stationary/unit walk after trivializing the orientation cover on its disk. Remove stationary steps and backtracks. A remaining walk of length at most five is either empty or a single elementary square. Any square it yields has the same four nonzero vertices as the walk, so cannot contain zero. A remaining walk of length at most seven has at most six steps by parity. After removing shorter closed subwalks and spurs, the only new possibility is a simple six-cycle. With two coordinate directions it bounds a two-square rectangle. With three directions each used once each way it lies in a unit three-cube. Its two missing vertices are either adjacent, in which case two adjacent boundary faces with no additional vertex fill it, or antipodal, in which case it bounds either of two three-face disks, each using one missing vertex. If all walk vertices avoid the open box (−L,L)^a, choose a disk avoiding it: the set of inside-box vertices in that unit cube is itself a face of the cube or empty and cannot consist of two opposite corners only. In the planar rectangle case every relevant grid vertex is on the original boundary. Thus all areas stated here apply in the same lattice shell. Disks for the normalized walks and trivial/stationary cancellations give equivariant disk extensions over the dual polygons.

In particular, if one can fill all dual walks in the shell with total area less than 12L², there is some facet with max_i|w_i(r)|<L. Otherwise the resulting quotient map from P to the antipodal shell would classify its orientation cover; its pushed fundamental 2-cycle would pair nontrivially with u², contradicting the cubical lower bound. To apply without presupposing that the walks avoid the box, assume for contradiction that all triangle vectors are outside and use the preceding fillings. A quick sufficient area bound counts at most one square around each vertex of valence at most five, and at most three around any vertex of valence six or seven. The actual reduced walks can give sharper counts.

For the genuine six-vertex triangulated RP², every physical vertex has valence five: Euler and closed triangular incidence give fifteen edges on six vertices. Its six dual pentagons therefore use at most six squares, strictly below twelve. Consequently *arbitrarily many* integral chains with combined edgewise absolute boundary at most one have a common zero on an actual physical triangle, irrespective of their total variation over the target or over its upper sheets. Apply this to even columns divided by two and to odd columns with their signed unit layers removed, as in FrustrationTwo.md. This selects one physical triangle with all the requested zero and unit coefficients. For any surface with at most two chains one can also use the angular test, even with many dual polygons: if each step has ℓ¹ length at most one and the total around each physical vertex is at most seven, two nonzero lattice vectors at unit distance make angle at most π/4. The short-arc orientation lift to the circle on the dual graph then extends over all dual faces by zero winding. This would pull the nonzero orientation square back from RP¹, a contradiction.

The W112 fleet reviewer independently checked the signed-support Alexander–Whitney computation, equivariant clipping, and sharp equatorial cycle for L=1. The physical norm and odd-layer reduction were independently checked in FrustrationTwo.md.

The six-vertex bound is sharp among genuine simplicial RP² targets when any number of chains is allowed. Already on seven vertices, three integral top chains have nonzero joint vector on all twelve triangles and combined variation exactly one at each of the eighteen physical edges. The explicit facet and coefficient table and a standard-library Python checker are at W112 commit 4eafdc9d65ea09697e741da7efacb79c71e6a5bd in SevenVertexJointVariation.py. The checker verifies the genuine simplex structure, edge valences, vertex links, connectedness, Euler characteristic and all oriented integer boundary coefficients. The surface comes from the quotient of the three-dimensional cubical shell: merge the three incident small squares at one antipodal corner pair into a hexagon and three disjoint pairs across face-center to edge-midpoint edges so that the resulting graph is trivalent. Its dual is the stated genuine triangulation. Its oriented top-chain values are the antipodal lattice vertex coordinates. The angular lemma still guarantees a common zero for any *two* chains on seven vertices of combined edgewise variation at most one, since every vertex has valence at most six. Thus the witness is also sharp in the number of chains in this range. This example concerns only the row-selection lemma and makes no claim of furnishing an acyclic nonextendible original complex.


## Exact universal cutoff on triangulations of RP²

For a fixed positive number a of integral top chains on an n-vertex triangulation of RP², require combined absolute boundary at most one at every physical edge. For a=1 a common zero is guaranteed at every size. Indeed a nonzero scalar cannot change sign in a unit integer step without becoming zero; its signs would orient the surface. For a=2 a common zero is guaranteed through n=8 by the angular argument, since each physical degree is at most n−1≤7. For a≥3 the guarantee holds at n=6 by the twelve-square lower bound. These cutoffs are exact.

The simultaneous-check source at 577e415e16150599916e53d66a55b8ba7be157b6:research/math-fleet/workers/w112/gen2/SevenVertexJointVariation.py includes both the seven-vertex three-chain witness and a nine-vertex two-chain witness. For the latter take a four-rectangle Möbius band, each rectangle triangulated by one diagonal, on the eight boundary vertices. Cap its boundary polygon with a ninth vertex. In a coherent local strip orientation assign the two triangles of the i-th rectangle, i=0,1,2,3, the successive vectors (1,0), (1,1), (0,1), (−1,1). The Möbius identification reverses the orientation across the seam. On the fan assign the eight values following the corresponding full eight-step antipodal square perimeter, with orientation signs chosen to agree across the band boundary. The explicit independently evaluated oriented-facet table has 16 nonzero vectors. At 12 edges its joint variation is one, and at the other 12 edges it is zero. A stellar subdivision of an arbitrary triangle propagates the old oriented coefficient vector coherently to all three new triangles. Every internal boundary cancels, the old edge coefficients are preserved, and all newly assigned vectors stay nonzero. This gives witnesses on every larger vertex count. Append zero coordinate chains to the seven-vertex one for every a≥3. Hence this classifies the universal joint-zero guarantee in both parameters.


## Per-column absolute boundary budgets on the six-vertex target

There is also an exact small-case test using individual total absolute boundary budgets. Replacing each coefficient by its sign, zero included, preserves its support and weakly decreases the norm of its physical boundary. This follows from the odd one-Lipschitz map ℤ→{−1,0,1} at each signed incidence. Consequently the exact minimum cost for each of 1024 facet supports is found by a 3^10 enumeration. In order of support size 0 through 10, the smallest costs are (0,3,4,5,6,5,6,7,6,7,6). The only supports of size five with budget at most five are the six vertex stars. In particular any two chains of boundary costs at most five have a common zero, and up to nine chains each of cost at most three do as well.

For selected odd columns first remove their signed unit layers, as in FrustrationTwo.md. Count the resulting nonzero residual chain budgets a,b,c for limits three, four and five respectively. With no other residuals, the budgets allow a family whose supports cover every triangle exactly when (a,b,c) dominates one of these minimal triples componentwise:
(0,0,3), (0,1,2), (0,3,1), (0,5,0), (1,2,1), (2,0,2), (2,4,0), (3,1,1), (4,3,0), (5,0,1), (6,2,0), (8,1,0), (10,0,0).
A chain of cost below three vanishes. A budget of six on even one chain already allows full support. The latter coverage statements characterize what the norm budgets alone force, without asserting that every extremal family comes from an acyclic upper sheet.

A self-contained reproduction uses the increasing orientations on the indicated triangles:
```python
from collections import defaultdict
from itertools import product

tri = ["123","124","135","146","156","236","245","256","345","346"]
edges = defaultdict(list)
for i,t in enumerate(tri):
    for j in range(3):
        edges[t[:j] + t[j+1:]].append((i, (-1)**j))
cost = [100]*1024
for v in product((-1,0,1), repeat=10):
    mask = sum(1<<i for i,x in enumerate(v) if x)
    norm = sum(abs(sum(s*v[i] for i,s in incid)) for incid in edges.values())
    cost[mask] = min(cost[mask], norm)
profile = [min(cost[m] for m in range(1024) if m.bit_count()==n) for n in range(11)]
assert profile == [0,3,4,5,6,5,6,7,6,7,6]
families = [[m for m in range(1024) if cost[m]<=budget] for budget in (3,4,5)]
minimal = []
for a,b,c in product(range(11),range(6),range(4)):
    if any(i<=a and j<=b and k<=c for i,j,k in minimal):
        continue
    masks = {0}
    for count,family in zip((a,b,c),families):
        for _ in range(count):
            masks = {u|v for u in masks for v in family}
    if 1023 in masks:
        minimal.append((a,b,c))
print(profile, minimal)
```
