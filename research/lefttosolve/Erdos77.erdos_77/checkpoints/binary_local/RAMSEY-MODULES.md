# Homogeneous modules of extremal Ramsey graphs

Let G have R(k,l)−1 vertices, with no red K_k or blue K_l. Let M be a homogeneous set: every outside vertex has uniform adjacency to M. Write r for the red clique number of G[M] and b for its blue clique number.

## Exact internal Ramsey order

Any graph on |M|+1 vertices with red and blue clique numbers at most r,b could replace M, preserving the outside graph and all cross colors. Every monochromatic clique from the replacement graph meets its new internal piece in some t vertices. The old inside graph has a same-color clique of size t, and all the selected outsiders connect completely to it whenever t>0. The resulting old clique has the identical cardinal. Global avoidance survives the replacement, contradicting optimality. Conversely M itself avoids the two larger local clique sizes. Thus

    |M| + 1 = R(r+1,b+1).

The graph may be off diagonal. The argument includes empty, full and singleton modules. RamseyModuleReplacement.lean works directly with finite native simple graphs and RamseyModuleInduced.lean transports the statement to the induced subgraph of an arbitrary homogeneous finset.

## Mixed modules and the outside split

When r,b≥2 the previously checked pivot-splice inequality gives R(r+1,b+1)≥r R(2,b+1)≥r(b+1). Hence |M|≥rb+r−1>rb. In particular G[M] cannot be properly colored with r colors: each color class is a blue clique of at most b vertices. For an adaptive twin tree, its red and blue clique budgets multiply to at least its order, and both budgets are attained by native cliques. Every tree module in an extremal graph is monochromatic. This is independent of the number of trees.

The red-complete outsiders avoid both a K_(k−r) in red, which could be joined to a maximum red clique inside, and a K_l in blue. The blue-complete outsiders satisfy the color-reversed statement. Counting all vertices gives

    R(k,l) + 2 ≤ R(r+1,b+1) + R(k−r,l) + R(l−b,k).

The two caps in this restriction are properties of an actual module. An arbitrary extremal graph need not have a proper nontrivial module.

## Every induced subset forces distinguishing outsiders

For any vertex subset S, let z be the number of outside vertices with at least one red and one blue edge into S. Delete these z vertices. If replacing S by a local extremal graph gained more than z vertices, the resulting coloring would beat the original critical order. The remaining outsiders split into the same two uniform colors. For arbitrary S, writing r and b for its actual clique numbers, these arguments give both inequalities

    R(r+1,b+1) ≤ |S| + z + 1,
    R(k,l) + 1 ≤ |S| + z + R(k−r,l) + R(l−b,k).

For instance, in a (3,4)-critical graph a four-vertex S with r=2 and b=3 forces every one of the four outside vertices to distinguish it. A three-vertex S with r=b=2 forces at least three distinguishing outsiders by the external inequality. Both lower bounds are attained in the first isomorphism class below.

## Exhaustive finite check

The ECMAScript verifier enumerates one graph for each labeled adjacency table. Each new vertex chooses a neighborhood among all subsets of earlier vertices. It rejects exactly the extensions containing a forbidden clique through the new vertex. At the last two orders, it tests every proper vertex subset of size at least two against the uniform-adjacency definition. It also computes every permutation of each surviving isomorphism representative and checks that the orbit partitions the entire set of enumerated labels.

| Forbidden red, blue | Critical order | Labeled avoiders | Isomorphism orbit sizes | Proper nontrivial modules | Avoiders at the next order |
| --- | ---: | ---: | --- | ---: | ---: |
| 3,3 | 5 | 12 | 12 | 0 | 0 |
| 3,4 | 8 | 17,640 | 5,040, 10,080, 2,520 | 0 | 0 |

Run `node module-census.mjs` and compare its stdout to `module-census.json`. These are finite computations with a direct exact algorithm. The Lean sources have a separate pin- and axiom-checked native workflow. The general limit in Erdős 77 remains open.

The checker also evaluates both distinguishing-outsider inequalities on every subset of every class, weighted by the independently measured number of labelings. For (3,4) it checks 4,515,840 labeled graph/subset pairs; 4,339,440 have a positive certified lower bound and 2,298,240 achieve that positive bound exactly. For (3,3) the corresponding counts are 384, 300 and 180. The complete output contains masks and canonical graph codes for equality witnesses.
