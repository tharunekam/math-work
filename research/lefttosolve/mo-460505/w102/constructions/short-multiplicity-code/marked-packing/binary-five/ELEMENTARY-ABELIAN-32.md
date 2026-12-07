# Elementary abelian regular actions on the 32 marks of weight three

There are exactly four classes, up to GL(5,2), of nine pairwise disjoint binary projective lines in PG(4,2). Developing their nine vector subspaces by binary translation gives the four candidate block systems for the 32 weight-three nonpivot marks. Class 3 cannot be realized by the 72 selected ternary host planes. The rank checks here leave classes 0, 1 and 2 unresolved.

## Why the binary partial spreads are exhaustive

Identify the 32 labels with the binary five-space and write addition as bitwise exclusive-or. Each marked pair occurs in at most one block. If x and y belong to a block B, translation by x+y interchanges them. The translated block must equal B, since it contains the same two points. After translating B to contain zero, every element of B therefore stabilizes it. As B has size four, it is a two-dimensional binary vector subspace. Each orbit consists of its eight affine cosets. Its three nonzero differences cannot occur in any of the other eight block orbits. Conversely nine direction triples with pairwise disjoint nonzero labels give 72 linear four-blocks and nine incidences at each of the 32 points.

The four uncovered nonzero vectors have xor zero: every selected triple has xor zero, as does the entire nonzero five-space. Four distinct nonzero vectors of xor zero form the nonzero translate of a binary two-space inside a unique three-space. They all form one orbit under GL(5,2). There are 155 three-spaces, each with seven such affine four-subsets, for 1,085 possible hole sets. Fix {4,5,6,7}. Its three nonzero binary differences are {1,2,3}. The images of the ordered basis vectors 1, 2, 4, 8, 16 can therefore be chosen in respectively 3, 2, 4, 24, 16 ways. This gives all 9,216 elements of the fixed-hole stabilizer.

Of the 155 direction triples, 101 avoid the fixed holes. Two independent exact-cover programs give 4,992 ways to partition the remaining 27 nonzero vectors into nine such triples. One applies all 9,216 stabilizer maps literally. The other generates the stabilizer from twelve elementary binary transvections and partitions the covers by graph traversal. Both find the following four orbits. Permitting every hole set accounts for 5,416,320 labelled covers. All labels are five-bit integers.

| Class | Covers at fixed holes | Stabilizer order | Maximum hosts in a direct six-label span | Rank-gluing result |
|---|---:|---:|---:|---|
| 0 | 384 | 24 | 5 | Unresolved |
| 1 | 1,536 | 6 | 6 | Unresolved |
| 2 | 1,536 | 6 | 6 | Unresolved |
| 3 | 1,536 | 6 | 8 | All 72 hosts in rank at most six |

The nine representative direction triples per class are in binary-partial-spreads.json. For each class six-seed-census.json records the complete distribution over all 169,911 six-subsets containing zero. Every six-subset is covered up to binary translation. The maximum attained by a smaller seed cannot exceed the maximum for six. These direct spans use only the inference that three known marks of a ternary host quadrangle span its fourth.

## The rank exclusion for class 3

The six original labels {4,5,6,10,12,23} generate 14 marks by repeated quadrangle joins. Independently, {1,2,3,11,13,16} generates 14 others with overlap. Both resulting subspaces contain the two whole blocks {2,13,21,26} and {5,10,18,29}. Distinct selected vector hosts intersect only on a short point; their complete short lists here are disjoint. Thus their rank-three vector spaces have zero intersection and span dimension six. Both six-generator subspaces containing them must coincide. Their combined mark labels then generate all 32 marks and all 72 host planes. These planes require 72·9=648 distinct ordinary points, while a rank-six ternary space has only 364 projective points.

The original coordinate witness in rank-3.json uses three rank nodes and 28 quadrangle joins. A separate Node checker transformed and replayed all 28 joins on each of the 1,536 labelled fixed-hole packings in class 3, for 43,008 checked coordinate steps. The general rank search includes submodular joins of two five-spans with a certified rank-four intersection and equality of six-spans containing two disjoint original host planes. A lack of an exclusion for the other classes records only this search outcome.

## Reproduction

```sh
python classify.py
node verify_orbits.mjs
python check_six.py
python rank_binary.py
node verify_rank_binary.mjs
```

The classification and its independent verifier use only the Python and Node standard libraries. The complete six-label census and rank discovery use NumPy. The optional discovery source rank_binary.py reuses the general algorithms in the adjacent cyclic-all folder; the two positive certificate replays can be run directly without that dependency.
