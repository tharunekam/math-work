# A context-free Sidon row with cubic cumulative digit growth

For every base k≥2 there is a fixed language of canonical base-k numerals whose values form a Sidon set and whose number of words with length at most J is Θ(J³). This attains the fixed-grammar cumulative cubic bound for positive differences of bounded multiplicity. The Sidon bound applies here with multiplicity one. The construction concerns that two-sum contrast class in the work on ordinary Erdős #41.

## Three independently pumped lengths

Work first in a macro-base K≥3⁶. Let d_j=3^(j−1) for 1≤j≤6. Use words

    d6 0^(2x) d5 0^(6z) d4 0^z d3 0^(4y) d2 0^y d1 0^x

for all nonnegative integers x,y,z. A grammar generating these words has productions

    S → d6 A
    A → 00 A 0 | d5 Z d3 Y d1
    Z → 000000 Z 0 | d4
    Y → 0000 Y 0 | d2

The block-length vector from the least significant macro-digit to the most significant one is (x,y,4y,z,6z,2x). The number of macro-digits is 6+3x+5y+7z. Each parameter triple has a different word since the nonzero markers recover the blocks. Elementary lattice-point counting gives Θ(J³) up to length J. For a prescribed base k take K=k^q≥3⁶. Encode each macro-digit with q base-k digits, using the unpadded encoding for the fixed initial digit d6. Substitution of fixed words in the grammar preserves context-freeness and scales length linearly.

## The six directions recover unordered pairs

In parameter order (x,y,z), the exponent of K occupied by d_j is (j−1)+v_j·(x,y,z), with

| j | v_j |
|---|---|
| 1 | (1,0,0) |
| 2 | (1,1,0) |
| 3 | (1,5,0) |
| 4 | (1,5,1) |
| 5 | (1,5,7) |
| 6 | (3,5,7) |

Given a sum of two word values, each macro-digit records a sum of tags, each tag occurring zero, one or two times. The digit is at most 2Σd_j=3⁶−1<K. Its ternary expansion recovers the six counts. Removing the known offset recovers for each j the unordered pair of projections in direction v_j, with repetitions.

For every partition of the six directions into two parts, one part spans ℚ³. Indeed, direct 3×3 determinants give exactly three dependent triples of indices, namely 123, 156 and 345. All intersect one another, each in exactly one index. No four directions can be coplanar, and no complementary triples can both be coplanar. These facts establish the partition assertion also when one part has at most two indices.

Suppose two pairs of parameters have equal projected multisets in every direction. Take one parameter a from the first pair and call the second pair b,c. Assign each direction to a matching value b or c, breaking ties arbitrarily. The directions assigned to at least one of these two points span ℚ³ and imply exact equality with a. Remove the common parameter from the multiset equalities. The remaining parameters have equal projections in all six directions and hence are equal. This proves the Sidon property, including diagonal pairs.

The partition criterion is also necessary for a linear projection family to recover all unordered pairs of lattice points. If two proper rational planes cover the family, take integral normals u,v. Under the full-rank assumption the planes are distinct and the normals are independent. The pairs {a,a+u+v} and {a+u,a+v} have identical projections in every direction. Translating a makes the arguments nonnegative. Thus the independence test fully characterizes pair recovery for this construction.

The companion checker computes all twenty determinants, tests every unordered nontrivial bipartition, and directly checks integer Sidon sums on the first several hundred parameter triples.
