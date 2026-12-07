# Eleven new Vega16 supports for the double-apex-deleted Vega theorem

The 30 native Vega13-map domains cover 65,268 of the 65,536 supports of the original index-three Vega graph. Eleven further maximal domains map into the index-three Vega graph with its two outer apex vertices removed. Their union covers 160 additional supports, bringing the unrestricted-weight total to 65,428. The 108 remaining supports do not map into any double-apex-deleted Vega graph of any index. This last exclusion concerns the homomorphism method alone.

The original labels are 0 through 7 on the eight-vertex inner Andrásfai graph, 8 through 13 on the exterior hexagon, and 14 and 15 on the two apices. The new fourteen-vertex target keeps exactly the inner eight and the six hexagon vertices. The eleven additional domains have decimal masks

    16383, 28671, 31743, 32511, 40959, 47103, 48639, 53247, 57087, 62463, 63999.

Each has fourteen vertices. The complete maps appear in the certificate. Of the 160 newly covered supports, 44 contain neither apex, 44 contain only apex 14, 44 contain only apex 15, and 28 contain both. By size the counts are 28 on eleven vertices, 69 on twelve, 52 on thirteen, and 11 on fourteen. No condition is imposed on weights inside any covered domain.

## How the published theorem applies

César Augusto dos Santos Bispo, *Metades esparsas em grafos livres de triângulos*, Universidade de São Paulo, 2024, Proposition 3.1.3 on printed page 28 (also Proposition 1.1.6 on page 8), proves the sparse-half conjecture for every blow-up of $\Upsilon_d^{10}-x=\Upsilon_d^{00}-\{x,y\}$ for $d\geq2$. Here $x,y$ are precisely the two outer apices. The audited 52-page source has SHA-256 f9fbed3c34b31e36dd5e4fb8163b2166ddf67216623b0e4ddc4359e8e89d9451. The earlier source assessment is in the worker's *Scope of Bispo’s Vega-graph results*. [Dissertation record](https://doi.org/10.11606/D.45.2024.tde-21082025-115625).

First consider a strictly positive rational normalized weighting $W$ on the fourteen-vertex target. Choose an even common denominator $N$, take the complete blow-up with class sizes $NW_b$, and apply Proposition 3.1.3. Taking exactly $N/2$ vertices yields class masses $t_b$ satisfying $0\leq t_b\leq W_b$, $\sum_b t_b=1/2$, and unordered edge cost at most $1/50$. Every nonnegative real normalized $W$ is a limit of strictly positive rational normalized weightings. A convergent subsequence of the selected halves exists in the fixed compact cube. The coordinate bounds, total mass and polynomial edge bound all pass to the limit. In particular, the target result covers zero-mass target classes.

For a positive or zero weighting on a source domain, push it to the target along the displayed homomorphism. In each target class of positive mass $W_b$, select the fraction $t_b/W_b$ of its original weights. Choose zero in classes of mass zero. Original edges map to target edges, and all products are nonnegative, so the selected source has unordered edge cost no larger than the target selection. This works for nonsurjective homomorphisms and arbitrary weights on a domain.

For a finite graph mapping into one of the eleven domains, compose the physical maps, then apply this argument to normalized uniform weights. In units of individual vertices, round the resulting occupancies in $[0,1]$ while preserving their sum $n/2$. A mass transfer between two fractional occupancies restricts the unordered edge energy to a concave quadratic, with quadratic coefficient zero or minus one according to their adjacency. At one endpoint the energy does not increase and at least one occupancy becomes integral. Iteration leaves at most one fractional entry. If $n$ is odd, discard this entry. The result has $\lfloor n/2\rfloor$ vertices and at most $n^2/50$ edges.

The machine-checked finite adjacency assertion is distinct from the use of the external Bispo result. The accompanying real-typed Lean declaration takes the fourteen-vertex target's sparse-half property explicitly as its hypothesis.

## Why four finite exclusions handle every index

In the index-$i$ target, write each core vertex as $(g,r)$ with phase $g=0,1,2$. Phases 0 and 1 have offsets $0,\ldots,i-1$ and phase 2 has offsets $0,\ldots,i-2$. Core edges directed $0\to1$ and $1\to2$ require nondecreasing offsets. Edges directed $2\to0$ require a strictly increasing offset. This follows by substituting the labels $gi+r$ in the original allowed difference interval $[i,2i-1]$. Ring adjacencies and ring–core adjacencies depend only on the six ring labels and the core phases.

Consider the core vertices of a source mapped to any such target. Orient their edges according to phase order. Every directed cycle would contain a $2\to0$ edge, contradicting the required offset inequalities. In the resulting acyclic graph replace each offset by the largest number of $2\to0$ edges on a directed path ending at that vertex. Edges $0\to1$ and $1\to2$ keep the weak inequality, and edges $2\to0$ increase the new offset by at least one. All ring choices and all attachments are preserved.

For an arbitrary source on $n$ vertices, these rank bounds place its image in the single target of index $\max(2,1+\lceil n/3\rceil)$. For a source on twelve vertices, paths have at most eleven edges. A path with $j$ strict edges ending in phase 0, 1, or 2 has at least $3j-2$, $3j-1$, or $3j$ edges respectively, whenever $j>0$. Consequently the new offsets in these phases are at most $4,4,3$. Thus a twelve-vertex source that maps into *any* target of the family maps into the single index-five target. This statement presumes an edge-preserving homomorphism and allows any nonadjacent pair to coincide.

The 108 outside supports have fifteen inclusion-minimal members, all on twelve vertices. The four isomorphism classes have representatives 22015, 22526, 24542 and 56286 and multiplicities 2, 4, 6 and 3. Each explicit permutation is checked in both directions on every adjacency and nonadjacency. The independent search tries every consistent possible image of each source vertex for the fixed index-five target. At each step it deletes from its unassigned neighbors the images that would violate the original edge. An empty domain prunes that branch. All four finite searches exhaust their alternatives. Every one of the 108 contains at least one verified obstruction, so none can map to any index. The complement identifies a precise remaining set for methods that use additional graph structure.

## Reproduction

The native original graph and its prior 30 domains are `notes/higher-vega/Vega16SupportLift.lean` at bac67835c58b4004518adc79ef1bef5bb8550577. Its originating green physical Lean receipt is f340b27f094f7de15d857514560d6e8b8530fe62. Run `python verify_bispo.py` next to `bispo-domains.json` to reproduce the 160 positive and 108 negative classifications. The source uses the physical labels above and lists every remaining mask.
