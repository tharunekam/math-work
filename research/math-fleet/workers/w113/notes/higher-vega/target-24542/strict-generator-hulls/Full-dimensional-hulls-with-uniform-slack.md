# Full-dimensional strict regions within the three remaining original price cones

In each of the three original open cases for Vega16 mask 24542 there are sixteen explicit full-dimensional convex hulls of primitive generators with a uniform strict sparse-half bound. On their union the minimum unordered energy of a physical fractional half is at most
\[
              \frac{1}{50}-\frac{194}{10^7}=\frac{99903}{5000000}.
\]
All 48 hulls have linear rank 12, or affine dimension 11 after normalization. In the complete sixteen-site weight simplex, every weight within total variation distance 194/10⁷ of their union has half energy at most 1/50−97/10⁷. A perturbation can put mass on any of the four absent physical sites.

| Original case | Primitive generators | Generators in the union | Largest single verified hull | Four-generator subsets in a common hull | Best uniform gap across its sixteen hulls |
|---|---:|---:|---:|---:|---:|
| 7 | 1,765 | 1,753 | 1,312 | 268,875,393,628 | 234/10⁷ |
| 85 | 1,618 | 1,606 | 1,204 | 207,467,383,305 | 244/10⁷ |
| 87 | 2,426 | 2,409 | 1,389 | 767,751,525,836 | 194/10⁷ |

The sizes in the fifth column count 1,244,094,302,769 distinct four-element subsets within their respective indexed regions, with duplicates between the sixteen hulls of the same region removed. Each subset certifies the entire convex hull of its four normalized capacities, including all its boundary. Subsets can be affinely dependent. The analogous total for five generators is 364,127,560,181,693, and for six it is 84,980,510,262,199,766. The numerical bounds apply to arbitrary mixtures of any number of generators from the same listed hull. Combining generators that share no such hull requires another argument. The [three-generator theorem](../three-generator-cones/Equality-on-original-generator-triangles.md) separately covers every generator triangle, including the balanced equality cases.

## Physical selectors and the gap

For a recorded generator vᵢ of mass Sᵢ the [physical packet](strict-hulls.json) designates a doubled half yᵢ. It satisfies 0 ≤ yᵢ ≤ 2vᵢ and ∑yᵢ = Sᵢ. Each site is filled or omitted except possibly one pivot. With the original twelve-site adjacency A, set
\[
 Q_{ij}=4S_i S_j-25y_i^{\mathsf T}A y_j.
\]
The program verifies Qᵢⱼ ≥ 0 on every recorded pair and Qᵢᵢ > 0. The certificates additionally provide a positive diagonal scaling z and a gap numerator t for each hull. Form
\[
 L_{ij}=10^7Q_{ij}-200t S_iS_j.
\]
For every row, the integer checker verifies
\[
 L_{ii}z_i\ \ge\ \sum_{j\ne i}\max(0,-L_{ij})z_j .
\]
To see the implication, discard the positive off-diagonal entries of L. After multiplying row and column i by zᵢ, the resulting symmetric matrix has a diagonal at least the sum of the absolute off-diagonals in that row. Its quadratic form is a nonnegative sum of squares of coordinate differences and squared coordinates. Adding the discarded entries back is nonnegative on the nonnegative orthant.

For normalized convex coefficients λᵢ, interpolate the physical halves yᵢ/(2Sᵢ) with those coefficients. Its energy equals 1/50 minus the sum of Qᵢⱼ λᵢ λⱼ/(200 Sᵢ Sⱼ). Apply the preceding inequality to the nonnegative vector with components λᵢ/Sᵢ. The resulting energy is at most 1/50−t/10⁷. Taking the smallest t in the certificate gives the displayed uniform bound. Total variation changes the minimum half energy by at most half the distance, by [clipping and refilling a physical half](../three-generator-neighborhoods/Ambient-neighborhoods-of-generator-triangles.md). Edge-preserving pullback and ordinary rounding give the corresponding sparse floor-half bounds for source graphs.

## Exact coverage

For each generator write down its membership in the sixteen specified hulls. A k-subset is counted once if all its generators belong to at least one common hull. Inclusion–exclusion over the sixteen index sets uses the binomial coefficient of the intersection cardinality. Counts are given for generator-set sizes 1, 2, 3, 4, 5, 6, 8, 10, 12, 16 and 32. They are counts of certified indexed subsets, independent of the choice of a geometric triangulation.

Run `python3 verify-hulls.py` with Node and NumPy. It regenerates all three original signed regions, authenticates the six compressed arrays, tests the actual physical selectors and all 28,760,391 mixed comparisons, certifies full rank modulo 65,521, and independently reconstructs the coverage using a dictionary of signed intersections.
