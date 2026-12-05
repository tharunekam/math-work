# Finite core check for at most 4k−1 missing ridges

For k=m−p≥4, a nonempty stopping family of missing p-faces in an integral-acyclic complex with complete lower layer must have at least 4k members. This is a computer-assisted mathematical result. The Lean-checked interfaces for integral filling and binary row independence are archived separately. The following finite enumerations and the written reduction have not been replayed by Lean.

The [repeated-vertex reduction](TwinStopping.md) takes any abstract stopping family with independent binary coface rows and at most 4k−1 members to another with k≤5 on at most 4k−1 vertices. In the primal it preserves nonemptiness, stopping, binary independence and the cardinality ceiling. Common-core deletion bounds the number of used complementary vertices. The cases k=1 and k=2 admit no such dual core: in rank one the only row is the empty set and independence permits at most one vertex, which would give a free ridge; in rank two a nonempty finite graph of minimum degree two contains a cycle, yielding a dependence. A nonempty family at k=0 has no physical coface and is already dependent.

For each k=3,4,5, enumerate the dual k-uniform families with no free (k−1)-ridge and linearly independent binary boundary columns. Normalize three facets around a common ridge; every potential solution contains such a triple, since the entire family has nonzero binary boundary and odd ridge degree must be at least three. If the current selected family already has a linear dependency, every extension has it too. Otherwise pick a current ridge of degree one. Each extension without a free ridge must add a facet obtained by adjoining a vertex to this ridge. Branch on all allowable existing vertices and one fresh vertex, which represents all unused names by permutation. After the branch using a given existing facet has been exhausted, exclude that facet in the subsequent branches on this selected ridge. This is exhaustive by choosing the first available facet in any hypothesized extension. The fresh-vertex branch is always last, so such exclusions never constrain unallocated vertex names. Every added facet can close at most k current free ridges. When the number of free ridges exceeds k times the remaining number of facet slots there is no admissible continuation. The first search with no open ridge would directly exhibit a counterexample.

Both implementations completed at every rank. Their search orders and representations of the binary matrix differ. The [column checker](dual_stopping_core_search.cpp) reduces a facet boundary against earlier sparse-column pivots, choosing the lowest nonzero ridge coordinate. The [row checker](dual_stopping_core_rowcheck.cpp) instead records the incident chosen facets as a word on every ridge. It proves independence immediately when a new row appears, and otherwise recomputes the entire matrix rank from the row words using highest-bit pivots. It chooses a different open ridge in ties and traverses its older vertices in numeric order.

| k | Maximum facets and vertices | Column-checker nodes | Row-checker nodes | Result |
|---|---:|---:|---:|---|
| 3 | 11 | 2,299 | 2,472 | Excluded |
| 4 | 15 | 72,104 | 73,101 | Excluded |
| 5 | 19 | 1,476,326 | 1,431,030 | Excluded |

The C++20 compiler was g++ (Debian 14.2.0-19) 14.2.0, with -O3. All six runs reached the `excluded` output and returned process exit status zero. The column source at `da255aaf5916258fb35e23b677401e76bc004547` has SHA-256 `28fce07cfe2c3db7c37e1fd53f646e699450a4ddf9acc9f9fe777eef6beb23ef`. The independent row source at `2e0831fcfe26b0f89eb286eb1dd87be76aaf8032` has SHA-256 `4850b192d8019798d4d116a573e2ed1740c35e0afe45118c55c276b743c95061`. To reproduce these exact counts, check out each source at its identified commit, compile each source with `g++ -std=c++20 -O3`, then run its executable with the rank, its displayed limit, and a node cap of 100000000. The cap exceeds every completed enumeration.

Consequently the registered conclusion holds when the original n-ridges missing from X number at most 4(m−n)−1. Use the canonical dimension-one, dimension-two and codimension-at-most-three results on their permitted inputs. Otherwise k≥4,n≥3 and 4k−1<(k+1)², so the established lower-skeleton theorem supplies a same-dimensional integral-acyclic extension containing the entire (n−1)-layer. In a maximal acyclic extension above it an incomplete n-layer would be a nonempty stopping family with independent binary coface rows, contradicting the result just proved. No conclusion for unrestricted missing-ridge counts follows here.

## Inclusive four-density

The sharper class-size analysis in [TwinStopping.md](TwinStopping.md) reduces the ceiling 4k to k≤6 on at most 24 vertices. The following two independent matrix checks exclude every reduced case. Both use two additional sound counting rules. A collection of open (k−1)-ridges in which no two have an allowed k-facet as their union needs at least one distinct future facet per member. Also, when adding a new candidate facet, every ridge in it with no previous occurrence needs a future neighbor. No other facet can simultaneously contain two different ridges of that one facet. Both implementations apply these inequalities before searching further. They use different ridge orders for their greedy incompatible collections and retain their independent column and row methods for binary rank.

| k | Facet/vertex ceiling | Column-checker nodes | Row-checker nodes | Result |
|---|---:|---:|---:|---|
| 3 | 12 | 2,964 | 3,790 | Excluded |
| 4 | 16 | 25,787 | 32,074 | Excluded |
| 5 | 20 | 73,501 | 76,952 | Excluded |
| 6 | 24 | 136,142 | 124,107 | Excluded |

All eight runs completed with `excluded` and exit status zero. The revised column source `62a8ea7c7f204f72f9ac466cba88e846f87fa798` has SHA-256 `2a09a88101b58d3fa4132dd07df37024c90d9785ac8a6c1da66ec9e0b66a3d4a`; the revised row source `85750967f276311d1705497f5e1ae9fe1dc32e15` has SHA-256 `4d9f361ef36bad2c4fdbc3909a68943ec6150e50e3063922a4e9160cd7f910e1`. The same C++20 release and optimization flags were used, with node budgets exceeding all displayed counts. In particular the resulting computer-assisted original theorem now includes **at most 4(m−n) missing n-ridges**. In the hard parameter regime 4k<(k+1)² still supplies the prerequisite lower layer. The unrestricted original remains open.

## Positive control at seventeen triangles

On the next rank-three input, both programs actually find an independent family with no free ridge. The row checker reached its first witness after 96,212 nodes with facet masks

`7, 11, 19, 22, 28, 49, 56, 42, 76, 73, 37, 100, 98, 194, 193, 162, 161`.

Bit i is vertex i, numbered 0 through 7. The seventeen triangles use 24 edges. Exactly 21 of those edges have degree two, and the remaining three have degree three. For a direct arithmetic check retain the seventeen rows indexed by used edges avoiding vertex 0, in increasing lexicographic order, and use the displayed order of increasingly oriented triangle columns. Exact rational Gaussian elimination returns determinant +1. Hence this is a positive instance of the *abstract* independence and stopping test while having an actual signed unit minor. The separate column checker found a witness after 490,128 nodes. Both returned exit status zero.
