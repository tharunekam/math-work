# Signed search in the marked 27-point plane

This calculation assumes specimen 323 extends to a balanced translation geometry, that its first marked nonvector plane P contains point 39, and that D(1334)=62. The mandatory native support has exactly three signed realizations, 1379, 1380 and 2748. Every exclusion here is conditional on these assumptions. All operations use the coordinatewise addition of the base-three digits in the point encoding.

For any two known points x,y of P, write d for their canonical projective difference, and t for D(d). Their physical third point z=t-x-y belongs to P. For one fixed required pair, z ranges over the entire remaining point domain, so this rule enumerates every possible t. Test all required parallel pairs for the same t, the capacity 27, and consistency with the universal signed mask. A nonzero t fixes the same signed sum on the partner axes [d+t] and [d-t]; its hole [t] must be long. The conditional per-point implications add more mandatory members. Deleting unsupported options, assigning singletons and inserting a point common to every candidate set preserve every genuine completion.

For a nonzero translation d, three known noncollinear points of P∩(P+d), or four arbitrary points there, force equality of the two planes. Indeed two distinct planes intersect in at most a line of three points. If P is invariant under two independent translations, each nonempty intersection with a translate contains a coset of their nine-element subgroup. Hence every difference of two points of P stabilizes P, making P a coset of a 27-element vector subspace, contrary to the marked nonvector hypothesis. Any period d of P must be short: otherwise the required pair x,x+d forces x+D(d)-d in P for all x in P. It follows that D(d) is another period, independent of d. Thus a forced period adds both translates of every point and rules out any other projective period. If the known intersection has exactly three points and a period is impossible, those three points must form a single physical line. These implications justify the extra test in this search.

At each stable unresolved state the driver splits the smallest remaining signed domain, breaking ties by the canonical direction. Split children are disjoint and exhaustive. When no such domain remains, the known points are closed under all pair joins. Their number is at least 20, hence they contain a noncollinear triple. Its hull is a 27-point plane by balancedness. A closed proper subset of fewer than 27 points gives a contradiction. A set of exactly 27 points at this stage is retained for further checks. A bounded search with any pending leaf is explicitly unfinished.

From the repository root, run the following commands using Node.js:

```sh
d=research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/conditional-39/native-host-check/marked-62
node "$d/search-marked-62.mjs" partition /tmp/marked-62-partition.json
cmp "$d/d108-partition.json" /tmp/marked-62-partition.json
node "$d/search-marked-62.mjs" tree 1379 1260 30 /tmp/marked-62-tree.json
```

The last command exhausts that particular subtree in 30 states. To extend an unfinished saved tree by another bounded number of states, pass its filename as the final argument after a fresh output filename. Before resumption, the driver checks the signed root, the saved tree digest, its classifications and its entire child partition. Every archived tree can also be independently regenerated from the root using its total processed node budget and compared with its recorded SHA-256. The universal signed mask SHA-256 is `9ffb917eb0bcf1aff0ee780e3f70d4eb902c348fd32c468a21c00a896f6af4ad`. Table-specific point masks are pinned by their JSON-array hashes in the driver.

The root has 54, 54 and 55 candidates for D(108) in the three respective tables. Single signed assignments reject 860, 2004 and 2171 in every table, leaving 52 distinct possibilities in their union. The first nine exhaustive recursive exclusions rule out 739, 788, 1260, 1581, 1600, 1608, 1947, 1980 and 2117 in all three tables: 27 certified subtrees, 680 states, at most 43 distinct values left at this milestone. The table records include branches, physical contradictions, and complete signed choices.
