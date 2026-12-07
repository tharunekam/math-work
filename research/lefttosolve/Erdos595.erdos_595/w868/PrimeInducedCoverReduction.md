# Prime induced subgraphs determine infinite clique-cover palettes

Written ZFC supporting theorem, 2026-12-07. Not a proof of the existence of a witness to Erdős 595; no Lean receipt yet. The finite modular decomposition is classical (Gallai); the finite clique-rank argument below supplies the needed infinite-graph version rather than assuming the finite theorem extends.

## Statement

For a graph G with finite clique number, a finite r >= 3 and any infinite cardinal lambda, G has a cover of its edges by lambda many K_r-free graphs if and only if every induced prime subgraph of G has such a cover. Here a module is a vertex set M such that each vertex outside M is adjacent either to all of M or to none of M. Prime means that all modules are empty, singletons or the entire vertex set. This convention includes one- and two-vertex graphs.

Moreover the proof is uniform over forcing extensions: fix G in a ground model. It suffices to cover the ground-model prime induced subgraphs, even if the covers themselves are new. In particular:

* Every K4-free graph resisting countable triangle-free covers contains an induced, connected, co-connected prime graph with the same resistance.
* For the ground thresholds rho_r of GroundCliqueCoverThresholds.md, a finite-clique-bounded ground graph A satisfies rho_r(A) = sup {rho_r(P): P is a ground prime induced subgraph of A}, with the supremum taken together with aleph_0. If rho_4(A) <= kappa < rho_3(A), at least one ground prime induced subgraph P is also a separator at kappa.

## Substitution lemma

Suppose the vertex set is partitioned into nonempty modules M_i. Between any two distinct modules all edges are present or all absent (apply the module condition in both directions). Let Q be the quotient graph. If Q and every G[M_i] have lambda-layer K_r-free covers, use disjoint palettes for internal and external edges. The internal palette is reused across every block; a clique all of whose edges have an internal colour is contained in one block. An external edge gets a colour from the cover of Q, determined by its pair of blocks; a clique all of whose edges have an external colour has distinct blocks, so would give a monochromatic clique of Q. The palette has size at most lambda+lambda=lambda. Conversely every block and the quotient (embedded by selecting one representative in each block) are induced subgraphs of G, so coverability restricts to them. Covers and representatives can be chosen simultaneously by AC. The equivalent edge-colouring formulation follows by choosing the first layer containing an edge.

The same argument gives the disjoint-union equivalence for an arbitrary set of components, not merely countably many.

## Maximal modules in a connected graph of finite clique rank

For nonempty G write w(G) for its largest finite clique size. If G is connected and M is a nonempty proper module, an edge crosses M and its complement (a finite path supplies one). The endpoint outside M is adjacent to every member of M, so w(G[M])+1 <= w(G).

The union of an inclusion chain of modules is a module: a vertex outside the union has uniform adjacency to any two members because a single chain member contains both. A nonempty chain of proper modules in a connected finite-clique-rank graph has proper union, since each has clique number at most w(G)-1 and a maximum finite clique would lie in one member if the union were all vertices. Thus Zorn's lemma extends every proper nonempty module to a maximal proper module, provided G has at least two vertices.

If G and its complement are both connected, distinct maximal proper modules cannot overlap. Suppose M,N overlap. Neither contains the other by maximality. Their union is a module, since an outside vertex sees each uniformly and the common vertex forces the two values to agree. Thus M union N = V. Put A=M minus N, B=N minus M, C=M intersection N; all three are nonempty. For any a,b,c in these respective sets, adjacency(a,b)=adjacency(a,c)=adjacency(b,c), by the module conditions. Varying one vertex at a time shows that the bit is constant over all cross pairs of these three sets. If zero, G is disconnected; if one, its complement is disconnected. Both contradict the hypotheses. Hence the maximal proper modules partition V (singletons are proper modules). Their quotient is prime: any proper quotient module with at least two blocks would lift to a proper module of G strictly containing a maximal proper module. This verifies the infinite step without any assumption on the order type of nested modules.

## Ground prime cover theorem

Use induction on finite clique rank, with the empty and rank-one cases immediate (no edges). Assume every ground prime induced subgraph has a lambda-layer K_r-free cover in the ambient universe. For a connected component C of G, proceed as follows, without recursing on a same-rank disconnected graph.

If C has a single vertex, there is nothing to cover. If the complement of C is disconnected, its complement-components partition C into modules with all cross edges present. Their number is finite, at most w(C), by choosing one vertex from each. Each block has strictly smaller clique rank because a vertex from another block is complete to it. The quotient is finite and hence has a finite K_r-free edge cover (single edges suffice). Apply induction to the blocks and the substitution lemma.

Otherwise C and its complement are connected. The maximal proper modules partition C by the previous proof; they have strictly smaller clique rank. Apply induction to them. Their quotient is prime and is isomorphic to a ground induced subgraph obtained by choosing one ground representative per module, hence has a cover by hypothesis. Apply the substitution lemma. This includes the case where the blocks are all singletons.

Finally combine covers of all connected components using the same palette. The reverse implication is restriction. At every recursion into a module the finite clique rank strictly decreases; there is no transfinite induction or cardinality bound on the number of blocks. The ground-model decompositions and choices are available as fixed sets in an extension. Finite adjacency, clique rank, the prescribed module partitions, and all induced embeddings are absolute. The construction of covers by induction works there even if the extension has additional subsets of vertices.

Primality itself is absolute: for two different vertices x,y, start with {x,y}, and at each finite stage add every outside vertex distinguishing two members of the current set. The union at omega is a module (any failure is witnessed at some finite stage), and every module containing the pair contains every stage. This is the smallest module containing x,y and is computed solely from the fixed ground adjacency and finite witnesses. A proper module of size at least two exists iff some such closure is proper. Thus a ground prime quotient stays prime.

For r=3 and a K4-free noncoverable G, the prime subgraph supplied by the theorem is itself K4-free, noncoverable and infinite. A prime graph with at least three vertices must be connected and co-connected: disconnected components are modules, and if every component is a singleton, any pair is a proper module; apply the same observation to the complement. Conversely any such prime witness is of course an original witness. This eliminates constructions relying solely on modular substitutions of coverable graphs, including arbitrarily large block families.

## Threshold consequence

Use the fixed-ground graph Cohen/random threshold definition and monotonicity from GroundCliqueCoverThresholds.md. If rho_r(G) <= kappa, every induced ground prime P has rho_r(P) <= kappa by restriction. Conversely if all these thresholds are <= kappa, in a kappa-coordinate Cohen extension every ground prime P has a countable cover. The assertion holds simultaneously (the set of ground induced subgraphs is ground-indexed; the Boolean meet of the top values is top). Apply the ground prime cover theorem in that extension. This establishes the supremum equality. If rho_4(G)<=kappa<rho_3(G), some P has rho_3(P)>kappa (otherwise their supremum is <=kappa) and restriction gives rho_4(P)<=kappa. The result also works for the random product by the corresponding threshold characterization.

For the prize, the open obligation is to construct a prime K4-free graph with uncountably chromatic triangle hypergraph on its edges, or a genuine ground separator with descent. The theorem imposes a restriction on candidate constructions, not a global negative result, and is consistent with Shelah's positive relative-consistency result.

Background: Gallai's classical finite decomposition is described in https://lmcs.episciences.org/5256/pdf (section on modular decomposition); all arguments for arbitrary sets used here are provided above. Prior threshold definitions: GroundCliqueCoverThresholds.md, commit 8e0c2ae8d5aacc3ae6c16ff53f482835cfad1e76.
