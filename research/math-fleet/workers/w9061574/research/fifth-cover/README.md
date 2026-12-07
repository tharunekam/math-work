# Five complete diagonals

The exact positive seventh-power construction covers every pair k,l with k≤l+2 and l≤k+2. It also preserves every pair recognized by the full composite-modulus gcd test, the entire sublattice with both exponents divisible by 7, and any prescribed finite list of additional positive coefficients.

The mask proof checks 127 proper divisors across all 166,320 residue classes. Each individual mask is checked for its low bits and downward-period closure; their bitwise union is exactly 2^166320−1. This reduces the full period proof to fast kernel-checked integer arithmetic.

The CRT base and modulus each have 980 digits. The original problem still asks for every pair in the two-dimensional plane. The verified band theorem has the exact scope stated in FifthCover.lean.
