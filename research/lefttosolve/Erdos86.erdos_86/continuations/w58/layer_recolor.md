# Layer recoloring: exact constrained maximum cut and parity-splitting obstruction

This is a new direction-preserving normalization problem and a finite obstruction to one natural relaxation. It does not solve CofinalSparseWitnesses.

## Recoloring with all crossing edges fixed

Fix any coordinate i of a square-free cube graph H. Identify its two facets with graphs A,B on a common m=n−1-dimensional site cube. Write P=A∩B, D=A△B, U=A∪B. Keep all crossing edges fixed and replace A,B by P∪X,P∪(D\\X), where X⊆D is arbitrary. Each site edge retains its original multiplicity zero, one, or two across the facets, so every mixed square retains its edge count. Thus all mixed-square constraints and their empty statuses are unchanged. Total edge count and every individual directional edge count are unchanged.

The only hard constraints on X are: for each full square F of U, the set F∩D must meet both X and D\\X. Indeed a square not full in U cannot be full in either recolored facet; a full square has all common edges present in both, and is full on a side iff all its differing edges receive that side's color. Since the original A,B are square-free, |F∩D|≥2 on every full union square. This is an exact not-all-equal (NAE) coloring constraint of arity 2,3,4. Every solution gives another square-free graph with exactly the same edge and direction counts; in particular it preserves global maximality.

The horizontal empty-square objective is exact. If F meets P, neither side is empty. If F misses U, both are empty. Otherwise F misses P and meets D, and exactly one side is empty iff the differing edges in F are monochromatic. Let z_0 count squares missing U, and z_r (r=1,2,3) count squares missing P with exactly r edges of U. The size-four case is full and hard, hence cannot contribute a monochromatic face. The empty count after a feasible recoloring is

    E_horiz = 2 z_0 + z_1 + z_2 + z_3 - Cut(X)/2,

where Cut(X) is a weighted cut on the vertices D: each size-two soft square contributes weight 2 to the pair of its two edges; each size-three soft square contributes weight 1 to each of the three unordered pairs. Weights add on coincident pairs. A size-two set contributes cut weight 0 or 2, and a size-three set contributes 0 or 2; in each case the latter means nonmonochromatic. This proves the identity and gives an exact constrained maximum-cut problem, not just a heuristic secondary objective. For an empty-minimizing global optimizer, the original split coloring maximizes this objective subject to the NAE constraints.

## A stronger parallel-splitting coloring and its exact certificate

Try to impose in addition that any pair of parallel differing edges in a square receives opposite colors. Form a constraint graph G on D by joining all such parallel pairs (even in non-full union squares), and also joining the two differing edges of every full union square with exactly two *adjacent* differing edges. Then a proper two-coloring of G satisfies all hard NAE constraints: a full union square with >=3 differing edges contains a parallel pair, as does one with exactly two parallel differing edges; the only remaining case is a hard adjacent pair. Conversely a coloring satisfying the hard constraints and splitting all parallel pairs is a proper coloring of G. Existence is therefore equivalent to bipartiteness of G, decidable by an exact odd-cycle certificate. The proposed extra condition automatically eliminates empty faces with three differing edges, or with exactly two parallel differing edges, on one side of the split.

If G is bipartite, fix one proper coloring of each connected component and independently flip components. The resulting colorings all preserve square-freeness and counts. For each nonempty P-free face, if some component meets its differing edges in both colors, it is never monochromatic; otherwise, if r distinct components meet those edges, the monochromatic probability is 2^(1-r). Hence the exact average horizontal empties equals 2 z_0 plus the sum of these probabilities over the consistent P-free nonempty faces. In particular, only singleton faces and adjacent two-edge faces can contribute, and an adjacent pair in different components contributes 1/2. This conditional estimate is stronger than independently choosing arbitrary colors, but requires bipartiteness.

## Explicit obstruction already for optimal facets in dimension five

The stronger coloring is not universally available even for two *globally maximum* facets that are translations of each other. In the existing direction-first encoding take the verified 56-edge Q5 witness

    A = 0xb6df79ef7a97e95ebff4,
    B = A translated by bit 0 = 0x79efb6dfb56bd6adbff4.

Their optimality is the exact finite result in empty_face_optima.md, not inferred from the recoloring experiment. The following seven distinct differing edges form an odd cycle of G; denote an edge by (direction, zero-bit endpoint).

    (2,8) --parallel-- (2,10)
    (2,10) --parallel-- (2,2)
    (2,2) --hard-- (1,0)
    (1,0) --parallel-- (1,8)
    (1,8) --parallel-- (1,12)
    (1,12) --hard-- (3,4)
    (3,4) --hard-- (2,8)

Every hard link is a square of U with exactly two adjacent differing edges; its other two edges are common. Every parallel link lies on an actual coordinate square. The replay constructs G directly, verifies the odd cycle, and verifies both graphs have 56 edges and are square-free. Therefore no direction-preserving layer recoloring can simultaneously satisfy the hard NAE constraints and split all parallel differing pairs for this pair of facets. This is not a counterexample to the original theorem, or even a proof that these layers occur in a global optimizer of dimension six.

For the same A, among all 3,840 coordinate permutations and translations applied to A, 3,630 produced a nonbipartite G (there were 1,920 distinct automorphic masks), including 24 of the 32 pure translations. In Q3 all 64 ordered maximum pairs passed bipartiteness, but 672 of the 21,316 pairs with both sizes at least eight failed. All 64 ordered Q4 maximum pairs passed. The Q3/Q4 exact optimum case is explained by every square having exactly three edges in those dimensions: if any difference occurs, precisely two differing edges occur on a full union square, and their original colors are opposite. Thus their favorable behavior cannot justify the stronger coloring in general.

The remaining possible route is the exact constrained cut objective without this overly strong parallel condition, or a bound on the cost of violating just a small fraction of parallel links in cofinal near-maximal facets. The present odd-cycle obstruction rules out a universal exact parallel-splitting lemma. It gives no asymptotic lower bound on the number of violated links. The replay exhausts all recolorings for 576 Q3 pair fixtures, verifies the hard NAE equivalence and weighted cut identity by actual face counts, and enumerates the proper-coloring component products on feasible fixtures. All counts are exact integers. It separately checks the complete automorphism orbit with explicit odd-cycle witness. Local replay passed; remote branch-triggered receipt is pending.
