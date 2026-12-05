# All-degree triangular minors for full relative simplices through rank sixteen

Let Δ be a finite simplex and K any subcomplex. Take the literal signed integer matrix A of a relative boundary of (Δ,K), with the same orientation convention on all faces. If its rational rank r is at most sixteen and its rank over F₂ is also r, then A contains an actual triangular r-by-r submatrix with diagonal ±1 after row and column permutation. Its r column labels form an integral basis of the column lattice. For integral-acyclic K, reduced exactness of the pair makes the image a kernel in a free group, hence primitive, and gives the required rank equality. The same proof works componentwise if a full-rank binary-independent selection of lower rows has no component of more than sixteen complementary facets under ridge adjacency.

Choose r physical rows independent over F₂. Complement their labels in the full ground. The resulting distinct facets form a binary-independent family of simplicial boundary columns: complementing a relative chamber touching any chosen row gives a ridge of its complementary facet and conversely. Indeed no chamber containing a chosen lower face can belong to the downclosed K. Thus every ridge of every complementary facet supplies an actual available chamber. Signs do not affect binary independence. The finite result below supplies a degree-one ridge. Remove its unique facet and repeat on the still independent family. Reading these chosen chamber labels in deletion order gives a triangle with unit diagonal. Its nonzero determinant certifies rational independence. For an arbitrary column of A, solve its coordinates at the chosen rows in the integral triangular basis; rational injectivity of projection on the full column span gives the integral expansion in every remaining row as well. The empty selection is allowed at rank zero.

For a proper subcomplex pair or an arbitrary masked differential, a private complementary ridge need not correspond to an available chamber. Such a case is outside this conclusion. The product with an actual unit minor, and the registered extension criterion for the appropriate chart, still need their stated hypotheses. The number sixteen here concerns the rank of this full relative boundary, not merely the number of prior top faces.

## The all-dimensional facet calculation

Every nonempty binary-independent family of at most sixteen distinct simplices of equal cardinality has a ridge occurring only once. Take the augmented boundary in cardinality one. There the family has at most one member. In cardinality two binary independence gives a forest and a leaf. An empty facet has zero boundary and cannot lie in an independent family.

In a nonempty closed independent family every occupied ridge has degree at least two. Some ridge has odd degree, since otherwise the sum of all facet boundaries would vanish mod two. Choose three of its distinct cofacets. If each facet has cardinality T, these have 3(T−1) other, distinct ridges. Any further facet accounts for at most two of them. To share ridges other than the root ridge with two root cofacets r+x and r+y it must have the form (r−i)+x+y. It then shares no ridge with the third. Consequently the family has at least 3+ceil(3(T−1)/2) facets. For T≥10 this already exceeds sixteen.

The executable starts from the unique three-cofacet configuration for each T=3,…,9. In every partial family it selects one currently free ridge. A completion must include a further facet obtained by adjoining one vertex to that ridge. It enumerates every used vertex and one new label, which represents all others up to relabeling fixing the partial family. It immediately discards binary-dependent partials by exact bit elimination on the full boundary. A closed partial already witnesses the existence question, whether or not further disconnected components were possible.

Two optional bounds shorten this finite argument. No further facet can cover two distinct free ridges of the same old facet. Among all currently free ridges, a new facet hitting at least two must be their union and therefore its full subset of covered free ridges can be explicitly listed. A Boolean set-cover recursion permits every such unselected facet plus every formal singleton, declining branches only when this enlarged list cannot cover the free ridges with the remaining budget. At any stage where the optional bitmask limit would be exceeded the code skips this check. The branch order chooses a ridge with the greatest number of available two-ridge unions and does not discard a branch on that score.

## Reproduction and scope of the threshold

The native checker is `free_facets.cpp`, source commit d9c737bf479343ac6c2b0632bcfbc7d099c52b9f, source SHA-256 `77f7206712daeb59b6e5bf0b9e631d72b5a6da37074aa11942d5cf09aaecce3a`. Each process exited zero. In increasing facet cardinality, the concatenated stdout below has SHA-256 `38f424b0d094d71d5167226df3e7642c9ad9661a7ca162a07652ff0f0c4ece9a`. The visits are counts by partial-family size, starting at three. This is an exhaustive native proof computation, without a Lean formalization of the enumeration.

```sh
g++ -O3 -Wall -Wextra -Werror -std=c++20 free_facets.cpp -o free_facets
for t in 3 4 5 6 7 8 9; do ./free_facets "$t" 16 || exit 1; done
```

```text
facet-size 3 cap 16 solutions 0 visited 1 3 8 24 80 320 1428 7081 36807 177901 582563 1051186 1194480 515729
facet-size 4 cap 16 solutions 0 visited 1 3 10 35 132 557 1712 4600 8537 10268 11166 9240 5190 744
facet-size 5 cap 16 solutions 0 visited 1 3 10 37 113 305 524 630 436 341 160 81 23 0
facet-size 6 cap 16 solutions 0 visited 1 3 10 16 28 50 83 40 0 0 0 0 0 0
facet-size 7 cap 16 solutions 0 visited 1 3 10 16 28 52 98 177 120 40 0 0 0 0
facet-size 8 cap 16 solutions 0 visited 1 0 0 0 0 0 0 0 0 0 0 0 0 0
facet-size 9 cap 16 solutions 0 visited 1 0 0 0 0 0 0 0 0 0 0 0 0 0
```

The earlier W112 tetrahedral classification already gives the stronger triangular bound of 22 for tetrahedra. Its eight-vertex 17-triangle Dunce hat input is binary independent with every edge incident at least twice. This is sharpness of the all-dimensional free-ridge assertion. Its ordinary boundary nevertheless has an integral unit minor, so this example places no upper bound on integral bases at rank seventeen.

- [Earlier W112 first closed tetrahedral cores](../stellar-coarse/FIRST-CLOSED-CORES.md)
- [Actual 17-triangle catalogue seed and signed full minor](../stellar-coarse/dunce_one_point_suspension.py)
