# Extending the six-line pencil in the 13-point Erdős 19 problem

Fix a point 12 and the six triples consisting of 12 and one of the pairs {0,1}, {2,3}, …, {10,11}. Suppose a linear pair-covering family on these points contains those six triples, has at least 55 lines and every line has size from 2 to 5. Every such family admits a proper coloring by 13 colors. This directory supplies exhaustive, independently replayable finite certificates for the pencil and every legal extension. It is a subcase of the full-support registered leaf.

Each additional large line misses the hub and contains at most one member of each pair. A line of size s consumes binom(s,2)−1 of the 23 units of loss from the 78 edges of the complete graph. The six spokes consume 12, so the additional blocks have budget 11. Their sizes have exactly 12 possible nonempty profiles. Once they are fixed, all remaining lines are precisely the ordinary pairs contained in no large block.

The coloring assigns an ordinary pair {x,y} the residue x+y modulo 13. The six triples receive 1,5,9,0,4,8 in pair order. A certificate permutes the six pairs and may flip either tip in each pair. It then supplies the color of each extra large line. The verifier reconstructs all lines and checks that any two distinct intersecting lines have different colors.

| Additional large lines | Isomorphism classes |
| ---: | ---: |
| 0 | 1 |
| 1 | 3 |
| 2 | 23 |
| 3 | 121 |
| 4 | 1,614 |
| 5 | 4,613 |

The 6,374 nonempty classes represent 233,418,832 labeled choices with this fixed pencil. The independent verifier checks canonical minimality under the whole group of 46,080 pair permutations and flips, the stabilizer order of each representative, and the direct labeled count for each profile. The orbit-size sums agree with the direct counts for all 12 profiles. All counts treat the additional large lines as an unordered family.

## Reproduction

Use GCC with C++17 support.

```sh
g++ -O3 -std=c++17 pencil-extensions.cpp -o pencil-extensions
./pencil-extensions 5
g++ -O3 -std=c++17 verify-pencils.cpp -o verify-pencils
./verify-pencils
sha256sum -c SHA256SUMS
```

Each TSV row contains the large-line masks in normalized order, the permutation index, and their assigned colors. The index is the lexicographic rank of the permutation of six pairs times 64 plus a six-bit flip mask. In each group element, a flip is indexed by the source pair. Source vertex 2j+t is sent to 2·permutation(j)+(t XOR flip(j)).

The statement for six initial lines under the original full-support, non-five-colorability and pair-budget premises is handled separately by the Lean candidate on the registered H4.R1.H1 leaf. The finite computations here also cover all allowed additional large lines when this pencil is present.
