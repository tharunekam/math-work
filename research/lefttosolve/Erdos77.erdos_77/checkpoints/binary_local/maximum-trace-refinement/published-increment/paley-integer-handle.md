# Integer handle for the seven-letter witness quotient

Take the five cyclic shifts of `v = (77,44,-8,-8,44)` in one block of five coordinates. Put a fresh copy of `v` in each of two separate five-coordinate blocks for the isolated symbols. Each of the seven rows then has squared norm `D = 9929`, and every nonconfusable pair has inner product zero. The handle consists of five copies of D on the first block and `149 v` on each of the other blocks. Its dot product with every row is `149D`. These exact integer calculations were accepted in the sibling module `RamseyPaleyHandle.lean` with the original native receipt.

For an s-coordinate code W, form the tensor of the s row vectors for each word. Distinct codewords have dot product zero by their separating coordinate. Each tensor has squared norm D^s and dot product (149D)^s with the tensor handle. Its handle has squared norm (5D²+2·149²D)^s. The integer form of Bessel’s inequality therefore gives

```
|W| * 22201^s ≤ 94047^s .
```

The ratio 94047/22201 is strictly below 17/4. The hypothesized words in the actual graph have all symbols among the twelve stated outsiders, and each two different words have a coordinate whose two letters occur together in no old witness. The projected quotient and all one-letter Gram constants are already kernel-verified. The finite-sum orthogonality, tensor-product, and all-dimension specialization modules are candidate proof sources pending a clean native check. The exact analytical limit 2+√5 for this fixed-list model uses Lovász’s pentagon theorem, as detailed in the adjacent capacity note.

The independent core sum infrastructure comes from the existing W16 `RamseyTripleEnergy.lean`, preserved without changes at `research/lefttosolve/Erdos77.erdos_77/checkpoints/binary_local/RamseyTripleEnergy.lean`.
