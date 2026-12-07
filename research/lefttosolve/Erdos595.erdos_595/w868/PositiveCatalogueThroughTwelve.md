# K4-free graphs requiring five colours through twelve vertices

Every K4-free graph with at most twelve vertices and at most 28 edges admits a proper four-colouring. The minimum at order eleven is 29 edges. At order twelve the minimum is 29 with an isolated vertex and 30 among connected graphs. The computation below starts with a single vertex and reads no graph data.

## Why the enumeration is exhaustive

Call a graph positive if it has no proper four-colouring. By successively adding edges that preserve K4-freeness, every positive K4-free graph embeds as a spanning subgraph of a maximal K4-free positive graph. Removing the added edges in reverse order preserves positivity at every step. It therefore suffices to enumerate the positive maximal graphs and close them under single-edge removals that preserve positivity.

For graphs of orders one through nine, attach one vertex to each smaller representative, trying every triangle-free subset of the representative as its neighbourhood. A four-clique introduced in this step would consist of the new vertex and three pairwise adjacent neighbours. Conversely, deleting a vertex from any K4-free graph gives a representative and a neighbourhood of precisely this kind.

For orders ten through twelve, there is always an independent triple. Indeed, a graph on ten vertices and its complement cannot both avoid, respectively, a four-clique and a triangle. For any vertex, either at least six other vertices are its neighbours or at least four are its nonneighbours. Among six neighbours there is a triangle or an independent triple by the six-vertex Ramsey theorem. A triangle there makes a four-clique with the vertex. Among four nonneighbours there is either a nonedge, giving an independent triple with the vertex, or a four-clique. The six-vertex fact follows by considering three neighbours or three nonneighbours of one vertex among the other five.

Remove three independent vertices from a maximal positive graph of order n. Its base B on n−3 vertices requires at least four colours, since a three-colouring could otherwise be extended with one fresh colour. Each removed vertex x has a triangle-free neighbourhood N in B. For any base vertex v outside N, adding xv to the graph must create a four-clique. Its other two vertices form an edge in N and are both adjacent to v. They belong to B because x has no neighbours in the removed triple. Thus N is an inclusion-maximal triangle-free subset of B. Likewise the neighbourhoods of any two removed vertices have an edge in common, because their mutual missing edge is saturated.

Enumerate the multisets of three such neighbourhoods. Repeated sets are allowed. Retain candidates that are saturated on every missing edge. A missing edge uv is saturated exactly when the common neighbours of u and v contain an edge. Direct colouring tests retain all positive maximal candidates. This recovers every maximal graph needed for the edge-deletion step.

The program tests colourability by branching on each available colour of an uncoloured vertex. Its colour is deleted from the choices of all neighbours before recursion. To identify isomorphs it buckets graphs using degree and neighbour-colour refinement. A graph is removed from consideration as a duplicate only after a bijection has been found that preserves both adjacency and nonadjacency for every vertex pair. A hash collision therefore cannot cause a class to disappear. The positive maximal filter tests failure of four colours. As a further check, each graph in its closure independently admits five colours.

## Results

| Order | K4-free base graphs requiring at least four colours | Maximal candidates | Positive maximal graphs | Positive graphs | Connected positive graphs |
|---|---:|---:|---:|---:|---:|
| 10 | 18 | 59 | 0 | 0 | 0 |
| 11 | 407 | 437 | 11 | 56 | 56 |
| 12 | 14,664 | 3,335 | 328 | 41,364 | 41,308 |

At orders one through nine the direct vertex-extension enumeration finds no positive graphs. The numbers of K4-free representatives at orders one through nine are 1, 2, 4, 10, 29, 120, 685, 6,431 and 103,164.

| Edges | Order 11 | Order 12, all | Order 12, connected |
|---:|---:|---:|---:|
| 29 | 14 | 14 | 0 |
| 30 | 22 | 134 | 112 |
| 31 | 17 | 771 | 754 |
| 32 | 3 | 3,335 | 3,332 |
| 33 | 0 | 8,867 | 8,867 |
| 34 | 0 | 12,557 | 12,557 |
| 35 | 0 | 9,825 | 9,825 |
| 36 | 0 | 4,446 | 4,446 |
| 37 | 0 | 1,201 | 1,201 |
| 38 | 0 | 193 | 193 |
| 39 | 0 | 20 | 20 |
| 40 | 0 | 1 | 1 |

The 56 disconnected positives of order twelve consist exactly of each order-eleven positive with an isolated vertex. A positive disconnected graph must have a positive component and the minimum order of such a component is eleven.

Lathrop and Radziszowski, *Computing the Folkman Number Fv(2,2,2,2,2;4)*, section 3.1, report 41,364 connected graphs with the stated order, chromatic lower bound and clique restriction. The enumeration reproduces their integer as the total including the 56 disconnected graphs. Jensen and Royle previously established minimum order eleven, and the 56 classes at that order are recorded in Remark 39 of *Small Folkman Numbers*. These published counts are comparison points. The executable uses neither count as an input. [Lathrop and Radziszowski](https://www.cs.rit.edu/~spr/PUBL/paper63.pdf) · [Jensen and Royle](https://doi.org/10.1002/jgt.3190190111) · [Small Folkman Numbers](https://www.cs.rit.edu/~spr/COURSES/CCOMP/cawfolk.pdf)

## Reproduction

From the directory containing the source, compile and run with a C++20 compiler.

```sh
c++ -std=c++20 -O3 -Wall -Wextra -pedantic critical_positive_catalogue.cpp -o catalogue
./catalogue
```

The [source](critical_positive_catalogue.cpp) and [execution receipt](positive-catalogue-receipt.json) record an executable finite verification. The full enumeration has not been replayed in the Lean kernel.
