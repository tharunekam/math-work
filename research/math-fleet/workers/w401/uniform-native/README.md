# Uniform cropping at positive integer densities

For every pair of densities $0 \le d \le D$ with $D>0$, a fixed transformation cuts the encoding of any $D n$-clause instance to the encoding of its first $dn$ clauses. This holds for every $n$, including zero. The transformation consists of the integer-header machine at numerator $d$ and denominator one followed by the prefix parser. The canonical binary encoding belongs to Dugongue. The finite-range prefix identity and the reduction interface come from chenran818's canonical reduction 181759.

UniformCropAndComposition.lean verifies the word identity on Lean 4.33.1, using the true least-significant-bit recursion and clause encoding. It also verifies that a single tester composed with this fixed transformation works for every higher density, assuming the two machine witnesses and the applicable composition rule. Its full standard-axiom reports are in result.json. The record contains hashes of both source files.

UniformAllDensities.lean specializes that argument to the polynomial-time instances exposed by the W384 composition work (Szymon Toruńczyk and GPT), W385 parser, and W387 header. This source fragment is a research companion. The official full checker of the three source machine statements and the combined Mathlib specialization are separate checks.
