# When bounded local incidence suffices for a same-vertex extension

Let n≥2. Partition every prescribed top simplex among bags H_i, the unions of their assigned top faces. Suppose distinct original bags meet on at most n−1 vertices. Each bag has a stable completion budget P_i, computable from its number of assigned top faces as in [SpareVertexBound.md](SpareVertexBound.md). Define M=max_i(|H_i|+P_i), and let D be an upper bound on the number of original bags containing any one vertex. If the total number of original vertices satisfies

    m > 4 D M³,

the registered input has an integral-acyclic completion on those same vertices. The vertices may all belong to old top simplices, and no bag needs a private vertex. A bag may share n−1 vertices with each of several others. There is no assumption on old lower-dimensional faces.

One may remove a fixed exceptional set C of ≤n−1 vertices from the incidence bound. Use m₀=|V minus C|, D=max ordinary vertex multiplicity, and the sharper M=max_i(|H_i minus C|+P_i). Then m₀>4DM³ suffices. This treats an arbitrarily popular set of hub vertices. A top-support bag always contains an ordinary vertex because its cardinality is at least n+1. The [sunflower allocation](SunflowerBags.md) gives a sharper count when the bags actually form a sunflower.

## Greedy allocation

Work on ordinary vertices only, beginning with the ordinary parts of all bags. Process each request for a single extra vertex in any order. Keep each vertex's current number of bags at most L=2DM. This holds initially. Write b for the number of bags. Since each original bag uses an ordinary vertex, b≤Dm₀. At every step there are at most bM current incidences, hence at most bM/L≤m₀/2 saturated vertices.

Let I be the bag requesting a vertex. Forbid every vertex of every current bag having a nonempty ordinary intersection with I. This includes I itself. There are at most ML such bags, since I has at most M ordinary vertices and each is in at most L bags. Their union therefore has at most M²L vertices. Since m₀>2M²L, a vertex is available outside the forbidden and saturated sets. Add it to I and increase its count by one.

Whenever another bag J already shared an ordinary vertex with I, the new vertex lies outside J. Therefore originally intersecting ordinary parts retain exactly their original common vertices. An originally disjoint pair can gain at most one shared ordinary vertex: after the first it can never gain another. Once the requests are filled, each bag has its P_i genuine spare vertices and retains every assigned original simplex.

## Integral gluing

Every subfamily of the prescribed boundaries generates a primitive independent sublattice of the full cycle lattice, as proved in [SunflowerBags.md](SunflowerBags.md). Thus the stable construction gives the local integral trees. With C empty, every enlarged intersection has at most max(n−1,1)=n−1 vertices, and the separated-block theorem patches them.

With C nonempty, choose one apex a in C. For enlarged bags whose original ordinary parts intersected, the entire intersection is unchanged, hence has at most n−1 vertices outside a. For all other pairs, their common ordinary part has at most one vertex, and the exceptional common part off a has at most |C|−1≤n−2. Again no n-set avoiding a belongs to two bags.

To patch with this last condition, take cone coordinates at a for the global top cycle lattice. Use local cone coordinates at a in every bag containing a, and at any local vertex otherwise. The rows chosen from a local bag are n-subsets avoiding its local apex and the global apex. They support a square unimodular matrix of that bag's local tree boundaries. No chosen row belongs to another bag. Thus the global submatrix on all chosen rows and all local top faces is block diagonal, with determinant ±1. Complete it with actual cone simplices through the global apex on the unchosen rows. On those new columns the latter rows give an identity matrix, and the chosen rows vanish. This remains valid for bags missing the global apex, whose unselected coordinates may contain nonzero entries of the old columns. The final n-complex with full lower skeleton retains every old face.

For fixed dimension, fixed upper bound F on assigned top simplices per bag, and fixed D away from up to n−1 exceptional vertices, counterexamples in this class have at most O_n(DF⁶) vertices. Equivalently any unbounded series of counterexamples with uniformly bounded separated bags must concentrate incidences on additional vertices outside every such fixed hub set.

The Python replay verifies all changed intersections on three examples with no private vertices. The largest uses 4,098 distinct ordinary vertices in 1,366 bags, and preserves every original three-vertex overlap exactly. The computation checks the allocation. The existence result uses the integral geometric argument above. It leaves the unrestricted original open.
