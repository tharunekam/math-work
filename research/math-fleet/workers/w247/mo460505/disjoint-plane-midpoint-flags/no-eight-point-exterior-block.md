# Eight-point exterior blocks are impossible

**Theorem.** In every physical plane P of a putative (133,3,13) geometry, the action of its thirteen center translations on its 120 exterior points has no nontrivial invariant partition except possibly into blocks of sizes 2, 3, 4 or 6. At size 6 every generator is fixed-point-free on the twenty blocks, and every marked physical ten-point pencil maps bijectively to a quotient orbit. At every one of the 26 lines, the twelve original pencils then occur in two groups of six pairwise color-isomorphic pencils.

We strengthen the [exterior block bound](exterior-permutation-blocks.md), which leaves the additional candidate b=8. Write pi_p for the involution induced by center p. We use three established facts. The thirteen values pi_p(B) are distinct at every block B. Each line of P has quotient pencil orbits of sizes five and ten. On the five-point orbits the fixed-point profiles of the three involutions are (1,1,1) or (1,1,3), while all three are fixed-point-free on each ten-point orbit.

## The three-fixed-point case

With fifteen quotient blocks each involution has an odd positive number of fixed vertices. These thirteen fixed sets are disjoint, so every generator has one fixed vertex except possibly a single a with three. There is exactly one five- and one ten-orbit at every line, as proved in the preceding bound.

Suppose a fixes a three-set T. Each q different from a fixes its single vertex outside T. Their line has a five-orbit containing all of T and that fixed vertex. On the other four vertices pi_q is a product of two transpositions, at least one joining two vertices of T. Distinct q cannot use the same edge. Twelve q would require twelve edges of a three-set, which has only three.

## The case of thirteen distinct fixed vertices

Label the fixed vertex of pi_p by p itself. Choose one of the two unlabelled vertices t. An ordinary five-point orbit for a physical line contains its three labeled fixed vertices. Write z for the other unmarked vertex on that orbit when the first is t. The marked reflection action has a unique ordering p,q,r of the three centers with the following table of transpositions; each generator fixes its own mark.

| Generator | First transposition | Second transposition |
|---|---|---|
| pi_p | t, q | r, z |
| pi_q | t, r | p, z |
| pi_r | t, z | p, q |

This is the action of three pentagon reflections, at their three distinct fixed vertices. The three admissible ordinary marked STS(13) flags and both choices of unmarked vertex are also verified directly from the original physical tables by the companion code.

An arrow p→q means pi_p(t)=q for two labels p and q. Whenever such an arrow exists, p and q are distinct because pi_p fixes p. The five-orbit of the unique physical line through p and q contains q, hence t. The table says that exactly two arrows whose two labels are on this line are present: they form a chain p→q→r after choosing its proper order. Every arrow thus belongs to exactly one two-arrow chain, since its labels determine its physical line.

The thirteen generator images of t are distinct. Each image is either one of the thirteen labels or the other unlabelled vertex. The number of labeled images is therefore twelve or thirteen; it is even by the chain partition, so it is twelve. Write d for the only generator with unlabelled image. The six chains have pairwise disjoint sets of active colors (their sources and middles). Their six terminal labels are distinct by injectivity of the images at t.

Take a chain p→q→r with r different from d. The active color r cannot be the middle of another chain: it is already the image of q at t, and q is a middle, not the source needed to precede r. Thus r is the source of a chain r→z→s. In the first chain's table pi_r(t)=z forces pi_p(r)=z. In the second chain's table pi_s(r)=z. The distinct-images property at r forces s=p. The physical lines (p,q,r) and (r,z,p) share the two distinct labels p and r, hence coincide, giving z=q. This contradicts pi_r(t)=pi_p(t) because p and r are distinct. Consequently each terminal label would have to be d, although six different terminal labels occur. This excludes eight-point blocks.

## Six-point blocks

There are now twenty quotient vertices. If any generator has a fixed point, every line through it must have a five-point orbit. Every other generator lies on one of these lines and consequently also has a fixed vertex. Each involution has an even number of fixed vertices in degree twenty. Thirteen disjoint nonempty fixed sets would require at least twenty-six vertices. Thus no generator fixes a vertex. Five-orbits are impossible, and each of the two ten-orbits for a given line lifts to six original ten-point parts with bijective, color-preserving projections. The same bijectivity for size-three blocks was already proved in the preceding result.

## Independent finite replay

Run `node fifteen-block-rows.cjs` and compare stdout with `fifteen-block-rows.json`. Besides verifying the local reflection table, the program separately tests the full one-vertex obstruction on both labeled physical STS(13) models. For each of the 26 choices of model and exceptional color d, it enumerates all 10,395 pairings of the twelve active colors, orients each pair into its possible two-arrow chain and keeps every injective image row. There are between 476 and 604 such rows per anchor. Requiring the six actual restricted permutation tables to agree gives zero rows for each of the 26 anchors. The direct chain argument above avoids relying on that larger enumeration.
