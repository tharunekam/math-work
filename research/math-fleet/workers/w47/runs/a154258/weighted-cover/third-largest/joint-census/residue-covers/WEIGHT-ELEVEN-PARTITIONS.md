# Complete finite prime partitions at weight eleven

The 449 primitive periods are partitioned on both input parities. The grids have 10,082 and 10,011 distinct admissible shifts. Starting from the independently obtained 1,187,884-bit full cofactor, the incremental discriminant calculation multiplies every one of the 100,923,376 new pair differences modulo the joint part outside weight ten. Combining these supports with the prior weight-ten result identifies all potential collisions. The existing verifier reconstructs and tests the full free cofactor for each parity without depending on the incremental calculation.

There are 898 period/parity entries and 129 recorded blocks with possible collisions. On 55 blocks, Pocklington certificates give the exact prime modulus and remove a crude multiplicity allowance. The complete certificates include 142 recursively proven primes, with largest proof subject 117 bits. The checker verifies that a factored part F of n−1 satisfies F²>n and that every distinct prime factor q of F has its own Fermat witness and unit gcd at exponent (n−1)/q. For the five new displayed moduli whose identity was left open, all 251,078,112 pair differences between distinct representatives were checked for coprimality. Previously checked unit partitions carry over on exactly the same grid and period group. When an entry omits its free part, the verifier obtains it by exact division of the group's residual by all stated block factors.

At this checkpoint 150 of the 202 admissible conductor/parity sectors have independent negative residue-cover proofs, with 2,161 branch nodes in total. The remaining cases are open in this checkpoint. Reproduce the arithmetic and the actual finite exclusions with the following command (the GMP helper is built as in WEIGHT-TEN-COMPLETE.md).

```sh
python verify-conductor-partitions.py weight11-residue-partitions.json /tmp/weight10-units --covers weight11-basis-covers.json --cover-checker "$PWD/sparse-column-cover.mjs"
```
