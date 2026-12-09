# Exact exhaustion ordinals for infinite-degree pruning

Fix infinite cardinals κ ≤ μ ≤ λ. Start with all vertices of a graph. At each successor stage retain a vertex if at least κ of its neighbors remain. At a limit take the intersection of all earlier layers. Write Lξ for the layer at ξ and e(G) for the first empty layer of a rayless graph. Ordinals and cardinal comparisons below use initial ordinals when appropriate.

**For rayless graphs on exactly λ vertices of maximum degree at most μ, the possible values of e(G) are precisely**
```
0 < δ ≤ μ⁺  and  |δ| ≤ λ.
```
For any θ>0, the minimum possible size of a rayless graph having a vertex in Lθ but outside L(θ+1) is max(κ,|θ|). The same rooted tree constructions realize every infinite threshold up to the multiplicity of their branches simultaneously.

## Locality under edits and vertex deletion

If fewer than κ incident adjacencies are changed at each vertex, every Lξ is unchanged. If fewer than κ vertices are deleted, Lξ of the induced graph consists exactly of the surviving vertices of the original Lξ. More generally for a set K of vertices, it suffices that every vertex outside K have fewer than κ neighbors in K. K itself can have any size. To combine changing edges with deleting K, require that the two graphs differ on fewer than κ neighbors outside K at each retained vertex, and that the discarded neighbors in each graph form a set of size <κ.

At a successor step, by induction the retained neighborhoods outside the exceptional vertices agree up to a set of cardinality <κ. Adding or deleting fewer than κ points does not change whether a set has cardinality at least κ. This uses closure under a finite union of small sets, valid even at a singular κ. At a limit the claimed equalities commute with arbitrary intersections. This also gives exact componentwise pruning for a disjoint union. In the special case of deleting a finite vertex separator, the individual trajectories of *every* surviving vertex are fully preserved in its component.

## Two upper bounds

Every nonempty induced subgraph of a rayless graph has a vertex of finite internal degree, since otherwise one can extend a finite simple path to a ray. Thus each nonempty layer loses at least one vertex at the next step. Choosing one distinct removed vertex at each earlier stage shows |e(G)| ≤ λ and gives existence before λ⁺. This cardinality bound was already proved in [the worker's transfinite pruning module](../../ranked/TransfiniteDegreePruning.lean).

For the degree bound, put γ=μ⁺. At any vertex v, there are at most μ neighbors. For each neighbor absent at γ, choose an earlier stage where it disappeared. Regularity of μ⁺ puts all these stages below a single b<γ. Consequently the neighborhoods of v inside Lb and Lγ agree. If v survives to γ, it survived b+1 and has at least κ such neighbors. Hence Lγ is fixed by pruning. Raylessness makes any nonempty fixed layer impossible. This argument also gives stabilization by μ⁺ for graphs with rays, with a possibly nonempty fixed layer. For an individual vertex the same continuity argument works at any limit of cofinality larger than its degree.

## Trees realizing all ranks

Fix a branching multiplicity ν≥κ and a root label θ. Form a tree of finite paths starting at θ: from a node labeled α include ν distinct children labeled β for every β<α. At a child choose a fresh copy index in ν. Adjacency joins a path to a one-step extension. A simple infinite path could first move toward the root only finitely often; it would then produce an infinite decreasing sequence of ordinals. Hence the tree is rayless.

At every stage ξ a node survives exactly when its label is at least ξ. At a limit this is ordinal continuity. At a successor, a node labeled above ξ has ν children of label ξ, all alive. A node labeled exactly ξ has no live children and at most one live neighbor, its parent. This computation works simultaneously for every infinite threshold κ≤ν. The root has exact last stage θ. If θ>0 the tree has max(ν,|θ|) vertices: finite sequences over a set of that cardinal give the upper bound, and the first generation gives the lower bound. With ν=κ this is minimal, since survival past stage zero requires κ neighbors, and surviving through θ requires distinct losses at every earlier stage.

For successor δ=θ+1 below μ⁺ take ν=μ and this tree. For δ=1 use isolated vertices. For limit 0<δ≤μ⁺ take the disjoint union of the trees of root labels θ in a cofinal subset of δ. Every θ used has cardinality at most μ. Each component has maximum degree at most μ. The first empty layer is the supremum of the component exhaustion ordinals, precisely δ. The union uses at most max(μ,cf δ) vertices; add isolated vertices to achieve exactly λ. This proves the stated spectrum, including δ=μ⁺ when λ≥μ⁺.

## Relation to Schmidt rank and to the Erdős 601 work

Schmidt rank zero means a finite graph. Positive Schmidt rank σ is the least admissible ordinal such that deletion of a finite set leaves components of strictly smaller rank. For every rayless graph of Schmidt rank σ, **L(σ+1) is empty**, for every infinite threshold κ. Induct on σ. For σ>0 take a finite separator from the definition. By induction each component of its deletion is empty by σ. Deletion invariance shows that Lσ of the original graph lies in the separator. The next layer is empty. This gives a bound by a graph invariant independent of the size of the vertex set.

For θ>0 the tree above has Schmidt rank exactly θ. Removing its root yields copies of all the smaller trees. Conversely any finite deletion misses an entire copy of each smaller tree; rank is monotone under subgraphs, so its components cannot all have rank below any ordinal smaller than θ. Thus the Schmidt bound is attained at every ordinal. Subdividing every edge of any of these trees exactly once gives the complementary example. All subdivision vertices have degree two, and all original vertices are isolated after stage one. When θ>0 the root has infinite degree at every threshold up to ν in the original graph and still does after subdivision. The subdivided tree therefore empties exactly at stage two, while it has Schmidt rank at least θ by topological-minor monotonicity. This shows the extent to which the two ranks can differ.

The existing Erdős 601 files establish that the first loss of a missing principal order type must occur at a nonzero limit stage. The examples here concern the total degree exhaustion time of rayless graphs. They show that the cardinal and degree bounds cannot be improved from raylessness and maximum degree alone. They impose no claim about which of these trees supports a counterexample to the registered ordinal partition problem.

[Earlier principal order-type loss theorem](../../ranked/FirstPrincipalDegreeLoss.lean) · [Schmidt's recursion and its topological-minor monotonicity, in *The Number of Topological Types of Trees*](https://doi.org/10.1007/s00493-024-00087-2).

## Lean sources

[DegreePruning.lean](DegreePruning.lean) proves locality and the degree continuity bound. [PruningRealization.lean](PruningRealization.lean) calculates all layers of a concrete word forest and proves it rayless. [RaylessDegreeBounds.lean](RaylessDegreeBounds.lean) proves the cardinal obstruction and bounds each word vertex’s degree. [PruningSpectrum.lean](PruningSpectrum.lean) states the full iff as `DegreePruning.exhaustion_spectrum`, padding the realization by disjoint copies to reach the prescribed size. The last two modules use [the finite-neighbor lemma](https://github.com/tharunekam/math-work/blob/3e82253d5685674680af3d23eea5039c0521115a/research/lefttosolve/erdos-601/verified-ordinal-families/FiniteNeighbors.lean) from the existing working repository. The ordinal realizations of exact Schmidt rank and the subdivision examples are in the manuscript. The finite-separator upper bound is formalized below.

## A rank obstruction for a missing principal order type

For a rayless graph on a missing nonzero principal order type let β be the first stage where the full order type disappears, at an admissible regular degree threshold. The earlier first-loss theorem says β is a nonzero limit and every preceding layer still has full order type. Every finite-separator rank certificate for this graph has rank at least β. In particular its Schmidt rank is infinite. Indeed, if a certificate had rank α<β, its (α+1)-layer would be empty, yet α+1<β. The proof works simultaneously for every infinite threshold. The new module constructs the certificate split using actual connected components of the induced graph after finite deletion, and proves the rank inequality for any nonempty earlier layers. [FiniteSeparatorPruning.lean](FiniteSeparatorPruning.lean).

[PrincipalSeparatorObstruction.lean](PrincipalSeparatorObstruction.lean) applies the rank bound directly to the Erdős 601 independent spectrum. At every admissible regular threshold the first loss ordinal bounds the rank of every separator certificate from below. In particular a rayless graph on a nonzero principal order type of infinite cardinality, with a finite-rank certificate, has an independent copy of the entire order type. Take the threshold to be ℵ₀.

## The first open Erdős–Hajnal–Milner boundary

Let β=ω₁^(ω+2). In any rayless well-ordered graph of carrier order type at least β, if iteratively deleting finite-degree vertices empties the graph in finitely many rounds, an independent subset has type exactly β. The carrier may be strictly larger than β. For any regular threshold κ, a finite exhaustion yields all infinite principal types α=ω^η below the carrier with |α|≥κ. An injective adjacency-preserving map carries every surviving layer into the corresponding ambient layer; this lets one pass to a smaller ordered copy before using the first-loss theorem. The condition on finite exhaustion also applies to examples of arbitrarily large Schmidt rank, such as once-subdivided trees. [HereditaryPruningSpectrum.lean](HereditaryPruningSpectrum.lean).

## Every ordered copy retains large layers in a counterexample

The graph can keep an uncountable residual. For β = ω₁^(ω+2), delete vertices with fewer than ℵ₁ remaining neighbors, counting degrees again after every deletion. If after any finite number of rounds the remaining ordered vertices have type below β, the original rayless graph already contains an independent copy of β. The residual may have the same cardinality as β. More strongly, if an independent β-copy is missing, then within every ordered copy of β the induced graph retains the full type through every finite round. The proof constructs the induced order embedding on every pruning layer and applies the first-limit-loss theorem on each copy. The same conclusions apply to any principal α=ω^η and any regular threshold κ≤|α|. [LocalPruningPersistence.lean](LocalPruningPersistence.lean).

## Finite paths against changing forbidden sets

In each round an opponent forbids fewer than κ vertices, knowing the entire play so far. The walker must take an edge to a permitted vertex before seeing the next set. The winning positions for n rounds are exactly the vertices in the nth degree-pruning layer, even for directed neighborhoods. A position wins the next round exactly when at least κ neighbors win the remaining rounds. For infinite κ the walker can also avoid every previously visited vertex. In particular, if a rayless ordered graph lacks an independent copy of the principal type α, then in every ordered copy of α and for every n there is a set of starting vertices of type α that works simultaneously against every fixed obstacle B of size less than κ. Each such start outside B begins a simple n-edge path disjoint from B inside the copy. This holds for every admissible regular κ ≤ |α|, including κ = ℵ₁ at the Erdős–Hajnal–Milner boundary. [AdaptivePathGame.lean](AdaptivePathGame.lean).

## The first move at an unbounded finite horizon

For every infinite κ there is a rayless graph with one root that wins every finite path game. For each fixed horizon n, at least κ neighbors can serve as the first move and still win n further rounds. Yet every individual first move loses at some finite horizon. The example uses finite descending words in the labels of ω+1, with κ copies of every smaller label. The root has label ω, and all its neighbors have finite labels. It identifies exactly where passing from arbitrarily long finite paths to a ray fails. [FirstLimitPathGame.lean](FirstLimitPathGame.lean).

## How many neighbors have each finite horizon

Suppose the forbidden-set threshold κ has uncountable cofinality. This includes regular uncountable cardinals and singular cardinals of uncountable cofinality. At a vertex winning every finite game, fewer than κ neighbors may work for all horizons. In that case, for every n there is some m ≥ n such that at least κ distinct neighbors win exactly m rounds and lose at m+1. The proof partitions the nonuniform replies by their last winning horizon and uses cofinality to bound the sizes of countably many smaller sets below a single cardinal less than κ. Their union still has size less than κ. In every rayless graph with a start winning every finite game, some such vertex has just finitely many all-horizon neighbors. This follows by applying the finite-neighbor characterization of raylessness to the induced set of all-horizon winners. [FiniteHorizonMultiplicity.lean](FiniteHorizonMultiplicity.lean).
