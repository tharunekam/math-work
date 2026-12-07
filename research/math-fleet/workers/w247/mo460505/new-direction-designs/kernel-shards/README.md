# Stock Lean certificates for the 66-point direction tables

Lean 4.33.1 accepted `W247.DirectionDesign.AlternatingFour.verified : Steiner design` for the literal A₄ table. The proposition requires 143 rows of six distinct points and a unique common row for every pair of distinct elements of `Fin 66`. The final theorem reports exactly `propext`, `Classical.choice`, and `Quot.sound`. [Native compiler receipt](AlternatingFour-receipt.json) · [Literal A₄ table](../direction-design-1.json) · [Formal proposition](../kernel/DirectionCertificate.lean).

Each incidence mask is checked against every literal block membership. For distinct points the bitwise intersection of their two masks must equal a single power of two. The proof derives the position of this bit from its binary logarithm, then deduces that the corresponding physical block is unique. The last step transports the resulting theorem to the original table through definitional equality of its block arrays. [Single-bit lemma](SingleBitCertificate.lean) · [Boolean reflection](BooleanCertificate.lean) · [Block-level assembly](BlockCertificate.lean).

For a fresh replay place stock Lean 4.33.1 on PATH and run the following command from this directory. It generates 36 modules with row and pair checks, a complete finite-index case split and the final physical-table theorem, as well as per-module compiler output and SHA-256 digests. An explicit binary may be selected with `--lean`. The optional `--build` directory must be empty. The source generator reproduces the native inputs recorded in the receipt.

```sh
python3 verify-shards.py AlternatingFour
```

The physical 133-point geometry would have to supply a 66-direction design at each point and many compatible 13-point sections. The verified theorem here concerns the specified 66-point design.
