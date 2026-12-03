# Characteristic-two admission check for mo-230767

The finite computation found no counterexample. Over the binary base field, exactly one subspace containing 1 satisfied the universal primitive-element test in each parameter case. Its set of elements was the subfield of size 2^n. The census tests no other parameters.

| Extension degree d | Subspace dimension n | m | Primitive elements | Normalized subspaces | Survivors |
|---:|---:|---:|---:|---:|---:|
| 4 | 2 | 2 | 8 | 7 | 1 |
| 6 | 2 | 3 | 36 | 31 | 1 |
| 6 | 3 | 2 | 36 | 155 | 1 |
| 8 | 2 | 4 | 128 | 127 | 1 |
| 8 | 4 | 2 | 128 | 11811 | 1 |
| 9 | 3 | 3 | 432 | 10795 | 1 |
| 10 | 2 | 5 | 600 | 511 | 1 |
| 12 | 2 | 6 | 1728 | 2047 | 1 |

For any nonzero w in W, multiplication by w⁻¹ makes 1 a member without changing the splitting hypothesis. If a scalar multiple of the intermediate field contains 1, the scalar belongs to that field, so the normalized subspace equals the field itself. RREF bases list each such normalized subspace once. The independent Gaussian-binomial count checks enumeration completeness.

For each primitive element θ the code forms the d basis columns of W, θW, …, θ^(m−1)W. Full binary rank is equivalent to the required bijection. A single failing primitive element rejects a space. Every surviving space is tested against all primitive elements. The power table for T is a full multiplicative cycle, which also verifies that the chosen quotient is a field.

A separate direct sumset enumeration for (d,n) = (4,2), (6,2), (6,3) agreed on the numbers of primitive elements, normalized subspaces and survivors. That cross-check used carryless polynomial multiplication, setwise subspace generation starting at {0,1}, enumeration of all sums, and the Frobenius fixed-point equation y^(2^n)=y.

The full run covered 25,484 normalized subspaces and made 44,481 rank tests. Run `python characteristic_two.py` to reproduce the JSON. The saved data include each modulus, survivor basis and the histogram of first failing primitive elements.
