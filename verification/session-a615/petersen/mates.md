# The mate permutations of a split cover

Session sess-20261210-0059-a615. This continues parity.md. It supplies
a small alternative to searching 15⁵ mate choices even on the trivial
double cover. The argument derives necessary conditions only. For the
classification implication, the eighteen explicit isomorphism witnesses
in lift-census.json suffice at all remaining leaves.

## From same-color mates to five permutations

A color consists of three base edges, whose six endpoints form an induced
matching in the Petersen graph. A pair of distinct edges of that color
in one sheet cannot be mates: any two of their endpoints have a common
neighbor in the Petersen graph (their two-subsets meet in one element,
so the complement of the union is a two-subset). Together with both
edges this gives a length-three path in the line graph, and a mate edge
would make a quadrangle. Therefore each color's center lines match the
three edges of one sheet to those of the other, giving a permutation
fᵢ of three symbols.

Use the base edge numbers in lift-census.json. For the five colors let
the edge orders, indexed by residues 0,1,2, be

| Color | Rank 0 | Rank 1 | Rank 2 |
|---|---:|---:|---:|
| 0 | 12 | 13 | 14 |
| 1 | 5 | 11 | 8 |
| 2 | 2 | 7 | 10 |
| 3 | 1 | 9 | 4 |
| 4 | 0 | 3 | 6 |

For two distinct colors i and j, adjacency in the base line graph
induces a bijection Tᵢⱼ between their three edges. In the displayed
orders it is x ↦ bᵢⱼ − x modulo 3. Here is the symmetric table of b:

| i / j | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| 0 | – | 0 | 0 | 1 | 2 |
| 1 | 0 | – | 0 | 2 | 1 |
| 2 | 0 | 0 | – | 0 | 0 |
| 3 | 1 | 2 | 0 | – | 0 |
| 4 | 2 | 1 | 0 | 0 | – |

This table can be checked simply by intersecting the endpoint sets for
the 15 base edges. If fⱼ(Tᵢⱼ x) = Tᵢⱼ(fᵢ x) for some x, the two
corresponding mate pairs together with the two sheet adjacencies give a
quadrangle. Therefore the conjugate of fⱼ by Tᵢⱼ differs from fᵢ at
every argument. Their quotient is a derangement of three symbols, hence
a three-cycle. Thus all five fᵢ have the same sign.

## Even case

Write fᵢ(x) = x + aᵢ. The no-agreement constraint becomes
aᵢ + aⱼ ≠ 0 for each distinct pair. Consequently at most one aᵢ is
zero and all other values coincide. This gives two constant nonzero
assignments (solutions 10 and 15, canonical model 0) and ten with one
zero (solutions 0, 1, 6–9, 11–14, canonical model 1). The two signs
of the common nonzero value are exchanged by swapping sheets.

## Odd case

Write fᵢ(x) = 2rᵢ − x where rᵢ is the unique fixed rank of this
transposition. The constraint is now rᵢ + rⱼ ≠ bᵢⱼ. This says that
the five fixed base edges are pairwise nonincident. They cover all
ten vertices and form a perfect matching. The six possibilities are:

| Fixed ranks in color order | Solution index | Model |
|---|---:|---:|
| 0,1,1,0,1 | 2 | 2 |
| 0,2,2,2,0 | 3 | 2 |
| 2,0,2,0,2 | 4 | 2 |
| 2,2,0,1,1 | 5 | 2 |
| 1,0,1,1,0 | 16 | 2 |
| 1,1,0,2,2 | 17 | 2 |

In particular, after reducing to common sign, it suffices to check two
explicit predicates on 3⁵ = 243 five-tuples; no search over 6⁵ tuples
of permutations or arbitrary matrices is needed. The source and target
incidence matrices of each assignment are certified separately by the
point and line permutations in lift-census.json.
