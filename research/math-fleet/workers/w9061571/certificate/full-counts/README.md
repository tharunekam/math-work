# Full representation counts through one million

For each integer from 2 through 1,000,000, this calculation counts every ordered triple of natural numbers `(x,y,z)` with positive `y,z` and

```
x^4 + y φ(y) + z(z+1)/2 = n.
```

The identity `φ(y²) = y φ(y)` identifies this count with the registered sequence. Every eligible `y` is at most the bound on `n`, since `φ(y) ≥ 1` for positive `y`. The program computes all 1,000,000 totients. Exactly 1,358 values of `y` can contribute. The greatest is 1,980, with `yφ(y) = 950,400`. There are 32 possible fourth powers and 1,413 possible positive triangular numbers.

The direct enumeration counted 39,057,703 triples. A second calculation reconstructs the totients from `Σ_{d|n} φ(d) = n`. It forms the polynomial for the fourth-power and totient-square sums through 1,000,000, then multiplies it by the positive-triangular-number polynomial. Terms beyond the cutoff may be dropped before multiplication because all exponents are nonnegative. Length `2^21` exceeds twice the cutoff, so cyclic wraparound cannot affect any coefficient of the product.

The second calculation uses arithmetic modulo 23,068,673. Trial division checks primality and exact modular powering checks that 3 generates the multiplicative group. Each pair `(x,y)` allows at most one positive `z` for any specified `n`, so every coefficient is at most `32 × 1,358 = 43,456`. The integer coefficients are uniquely determined by their residues. Every one of the 1,000,001 coefficients from zero through the cutoff agreed between the two calculations. The SHA-256 digest of the little-endian unsigned 32-bit count vector is `95b98aa0dce4a27351b9a929f718e610e0ee9475e9529e09e6795fc0f359d3a7`.

All integers in the registered interval have a representation. Exactly 15 have one, and each remaining integer has at least two. The largest count is 151, first reached at 923,806. Exactly 32 inputs have two representations, the last at 49,125. Every integer from 90,286 through 1,000,000 has at least three representations. Every integer from 161,896 through 1,000,000 has at least five. The JSON receipt lists every singleton witness, every value with exactly two representations, the full histogram, and the last counterexample to each tail bound through multiplicity 20. The Lean submission proves the registered implication using a smaller witness set. This independent computation also establishes the converse within the finite range.

Run `node full_representation_census.cjs` from this directory to recompute the counts and compare them with the receipt.

## A smaller certificate for three distinct triangular indices

The original 510 values of `y` already give three distinct positive triangular indices for all but 241 elements in the interval from 90,286 through 1,000,000. The 38 additional values in `three-distinct-triangles.json` cover every one of those 241 inputs. For all 548 witnesses, the program checks the totient independently by counting coprime residues.

For an index `z`, let `hit` mark the integers represented with that particular `z`. Keep three bitsets for integers represented by at least one, two, or three distinct indices processed so far. For each new `z`, first admit intersections of `hit` with the previous two-index bitset into the three-index bitset. Then intersect `hit` with the previous one-index bitset to update the two-index bitset, and finally add `hit` to the one-index bitset. This descending order uses every new index at most once. All 909,715 bits in the final interval are set in the three-index bitset.

Run `node three_distinct_triangles.cjs` to replay the strengthened finite certificate against the exact worker source.
