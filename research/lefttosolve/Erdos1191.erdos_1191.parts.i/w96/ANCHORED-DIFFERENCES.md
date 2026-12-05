# A matching bound for extending a finite Sidon prefix

Let a Sidon set contain an earlier finite prefix F and later points E. Write D for the positive differences of F. Every positive difference of two points of the Sidon set uniquely determines its ordered endpoints. This is the form of the Sidon property used by the pinned Lean library.

Fix two old marks a < b, and put d = b − a. Let U contain every gap x − b and x − a that a proposed next block could use. For example, if the next marks must lie in an interval J above b, discard every x in J for which some x − f belongs to D, then take the two gaps to a and b from the remaining candidates. These exclusions use only F and J.

For each x in E, the two gaps form an edge {x − b, x − a} = {u, u+d} of the graph on U. Distinct x produce vertex-disjoint edges: equality of any two gaps forces their upper endpoints x to agree by the Sidon property. Thus every vertex cover of this graph bounds the size of E. Writing U as its maximal runs within each residue class modulo d gives the explicit bound

$$
 |E| \leq \sum_{P} \left\lfloor |P|/2 \right\rfloor
     = \frac{|U|-\#\{P:|P|\text{ odd}\}}{2}.
$$

Each run is a finite path. Taking its second, fourth, and subsequent even-indexed vertices (indices start at one) covers all its edges. Pairing consecutive vertices starting at its first vertex gives a matching of the same size. This proves the exact cover and matching formula, including singleton runs. The upper bound may become smaller by retaining only edges from individually admissible x.

For more than two old marks, each subsequent x needs a translate x − F inside the unused differences. Such translates for distinct upper endpoints are disjoint. Any fixed C meeting all these translates gives |E| ≤ |C|. There is also a version across intervals or dyadic shells: if for every point x of every selected disjoint block some earlier anchor a gives x − a in one common C, the sum of the block populations is at most |C|. Each block may use different anchors. Apply the positive-difference injection to one chosen gap per point. With a fixed pair a,b and several windows, the path formula then counts the runs of their *union* of available gap vertices, so a gap cannot pay at multiple cutoffs. The Lean source gives the common-cover and two-anchor statements. The explicit path formula above is an ordinary finite graph argument.

## A sharp example

Take F = {1,2,7} and J = {10,…,15}. The old differences are 1,5,6. Neither 12 nor 13 can be added, since 12−7 = 7−2 and 13−7 = 7−1. The four candidates 10,11,14,15 individually extend F. For old anchors 1 and 2 their edges are (8,9), (9,10), (12,13), (13,14). The two vertices 9,13 meet every edge. Thus at most two points from J occur in any extension. The pair 10,14 realizes the bound.

Three future marks would need three fresh within-window differences and nine cross differences to the three old marks. Both cardinality tests pass: {2,3,4} remains available within the interval, and the individually admissible candidates collectively have nine distinct cross gaps. The two fixed anchors alone have six available gap labels, also enough for the elementary budget of two per proposed point. Their arrangement into two odd paths gives the sharper obstruction. The numerical verifier enumerates all 64 subsets of J.

## Relation to the registered problem

The conjecture requires an obstruction at some horizon for **every** positive critical growth coefficient. W69's finite reformulation supplies the rank caps and its extension inequalities count available within-block differences. This additional bound applies to the joint placement of cross differences once an old prefix or previously occupied gaps are fixed. The sharp example excludes one interval configuration. To deduce the universal statement, one still needs to force an insufficient cover for every putative infinite sequence at the critical rate, or to find another uniform contradiction.
