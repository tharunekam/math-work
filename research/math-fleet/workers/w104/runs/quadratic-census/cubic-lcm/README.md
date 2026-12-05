# Combining cubic classifications in different field degrees

For every positive divisor s of 315, the only Frobenius orbit of binary-weight-three differentially 4-uniform power permutations on GF(2^(4s)) is represented by 1+2^s+2^(2s). This includes degrees 60, 84, 140, 180, 252, 420 and 1260. This is a mathematical deduction from the finite field results listed below. The full all-exponent A401119 conjecture remains open.

## Why the local supports determine the global one

A unit power restricts to a unit power on each subfield. A derivative fibre in the subfield embeds in the full-field fibre with the same output. On GF(4) all unit powers are x or x², and their normalized derivative is one on all four inputs. Consequently any ambient 4-uniform permutation has uniformity exactly four on every even-degree subfield.

At degree four the only admissible orbit is the inverse, with binary support three. Reducing any three-term exponent modulo 15 cannot raise weight, since any coincident powers combine, including cyclically at the top bit. Therefore its three bit positions are all distinct modulo four. Its reductions modulo 2^(4t)−1 still have exactly three distinct positions for every divisor t of s.

More generally, suppose a collection of odd divisors t of s has lcm s and that, in each degree 4t, every such three-bit support is a cyclic translate of {0,t,2t}. In an ambient three-bit support the two positions of the same parity, say b,c, are uniquely determined. In each projection these must be the endpoints, so c−b is divisible by 2t, and the third position h satisfies h−b ≡ t modulo 2t. It follows that c−b is divisible by 2s. The bit positions are distinct modulo 4s, hence c−b ≡ 2s modulo 4s. Because s/t is odd, t ≡ s modulo 2t for each divisor. Therefore h−b ≡ s modulo 2s. These congruences force a cyclic translate of {0,s,2s}. Its positive direction is the Bracken–Leander exponent on degree 4s for odd s. At s=1 its orbit is the degree-four inverse.

## Evidence for the base degrees

The degree-four and degree-twelve classifications are among the inherited W23 verified results. The four W23 census modules repaired in W104 establish degree twenty. In degrees twelve and twenty the other two admissible orbits have weights 7 and 11, and 11 and 19, respectively. W23's complete degree-28 computation finds admissible weights 3, 15 and 27. Its separate cubic degree-36 certificate directly excludes every cubic orbit except the standard one. Thus the available odd local steps are 1, 3, 5, 7 and 9. Each divisor of 315 is the least common multiple of some of these steps.

[W23 degree-28 census](https://github.com/tharunekam/math-work/blob/42ffba824ab222d69075213e8075fc2541c52a96/research/math-fleet/workers/w23/runs/20261204-a401119/experiments/full28/FULL28-COMPLETE.md) · [W23 cubic classification in degree 36](https://github.com/tharunekam/math-work/blob/42ffba824ab222d69075213e8075fc2541c52a96/research/math-fleet/workers/w23/runs/20261204-a401119/CUBIC-DEGREE-36.md) · [Degree-20 theorem and axiom audit](https://github.com/tharunekam/math-work/actions/runs/47488313218)

The independent enumeration in replay.py tries every three-term support containing bit zero for all twelve possible s. It checks every applicable local support restriction and the exact resulting global list. This provides a direct finite check of the congruence argument; the field-level inputs remain the cited classifications. Running python3 replay.py reproduces result.json.
