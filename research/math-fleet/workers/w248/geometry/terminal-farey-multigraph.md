# A terminal Farey multigraph obstruction and inverse spreading

Fix odd n>2 in the original signed problem. For each primitive vector v write [v]={v,Sv,−v,−Sv}. Let F be the last sphere. Its first-column classes are the vertices of the following multigraph. For each entire right rotation four-cycle lying in F, take any of its matrices with primitive columns u,w and add an edge from [u] to [w]. The right rotation sends (u,w) to (w,−u), so the unordered pair is well-defined. Keep all parallel edges and loops. It is an arithmetic subgraph of the modular determinant-one basis graph modulo signs and quarter turns: representatives of adjacent endpoint vectors make an oriented determinant-one basis. Every endpoint class is occupied since both rotated points belong to F.

Let V denote the occupied *nonaxial* classes and E all such edges. The axial class [e₁] is isolated. A terminal matrix with first column ±e₁ is in the marked pair ±⟨T⟩; its right rotation is strictly earlier by the negative representative's exact rotation-predecessor identity. No terminal matrix can have first column ±Se₁ at all. The axial closed cylinder always contributes at least twice its terminal sources.

Assume each nonaxial cylinder's set of occupied cyclic phase indices C omits at least two residues. This follows, in particular, from the total signed bound |F|≤2n−4, because every occupied phase in a nonaxial cylinder has a pair of opposite signs. Then the actual terminal surplus satisfies

    g_(D−1)−g_D ≥ 4(|V|−|E|).

Indeed on a nonempty paired cylinder the outside slots bordering the cyclic occupied set C contribute e≥2: any nonempty subset of a circle with at least two omissions has at least two distinct exterior neighbors. The exact previous [phase identity](terminal-ladder-phases.md) gives signed closed-doubling surplus 2(e−2|D_c|) on this cylinder, where D_c denotes its doubled phase set. Inversion swaps whole left S-four-cycles with whole right S-four-cycles, so Σ_c |D_c|=|E|. Sum over disjoint physical cylinders and apply the terminal boundary inclusion. The axial contribution has nonnegative surplus, as above. In particular a terminal increase under the stated sparsity (even if |F| tends to infinity) forces a connected component of the arithmetic multigraph having at least two more independent edges than a spanning tree, i.e. |E_component|>|V_component|. Isolated nonaxial classes supply an extra positive term irrespective of the size of the other cylinders.

## Inverse spreading

Fix the cylinder of M=[[a,b],[c,d]] with primitive first column (a,c). At a doubled phase t, both MT^t and SMT^t have length D, hence their inverses also lie in F. Those inverses have respective first columns

    (d+tc,−c),  (b+ta,−a).

For an odd modulus, fixing a nonzero second entry y in a class [u] allows at most one first entry except for the sole possible diagonal class [(y,y)], which can contribute both y and −y. To see this, in the list (u₁,u₂),(−u₂,u₁),(−u₁,−u₂),(u₂,−u₁) the second entries are distinct unless some coordinate vanishes or u₁=±u₂. A zero coordinate duplicates only the zero second entry; a diagonal orbit has first entries ±y at second entry y. If y is not a unit, the diagonal exception is not primitive and cannot occur.

The additive orders of a,c have lcm n because their ideal is the full residue ring. At least one of them thus has additive order ≥√n. Choose that nonzero entry. On any linear interval of phase indices of diameter strictly less than √n its varying inverse-column coordinate is injective. Consequently m doubled phase indices in such an interval force at least m−1 distinct occupied inverse cylinders, and at least m if the relevant diagonal class does not occur. For every odd prime-power modulus one of a,c is a unit, and the same conclusion holds over the *entire* parameter circle, with no short-interval hypothesis.

For two doubled indices t,t+h whose two ordered inverse classes both repeat, the fixed-second-coordinate argument gives additive-order restrictions. For c, either hc=0 or the two first coordinates were ±c in the exceptional diagonal orbit and (h−2)c=0 or (h+2)c=0. The analogous alternative holds for a. For h=1 this would force 3a=3c=0 and hence n|3; at all larger odd n two adjacent full horizontal S cycles have different ordered inverse class pairs. More generally n divides lcm(|h−e|,|h−f|) for some e,f∈{0,2,−2}, whenever both factors are nonzero. These are constraints on a potential failure; alone they do not exclude cycles in the full terminal Farey multigraph.

## Original marked data

The complete 285-terminal-set corpus contains 65 full right rotation four-cycles, including 15 loops in the quarter-turned primitive-vector graph. All 1,187 connected components of the graph on occupied classes (including the optional isolated axial class) are trees or unicyclic. Every nonempty component has at most two edges. This includes every odd n through 1024 whose actual signed terminal sphere has more than 24 elements. At these levels the sparsity assumption on C also holds directly, including the few where |F| itself may exceed 2n−4. Reproduce the exact multigraphs with `node verify-terminal-farey-graphs.mjs`. The argument is an unconditional reduction to the modular-basis obstruction, not an exclusion of such obstructions at unbounded level.
