# Stock Lean certificates for the 66-point direction tables

Lean 4.33.1 accepted the original literal 66-point tables for the A₄ construction and the Klein-four construction. The final theorems are `W247.DirectionDesign.AlternatingFour.verified : Steiner design` and `W247.DirectionDesign.KleinFour.verified : Steiner design`. Each proves that the table has 143 six-point blocks and that each distinct pair of elements of `Fin 66` lies together in exactly one physical block. Both theorems report precisely `propext`, `Classical.choice`, and `Quot.sound`. [A₄ compiler receipt](AlternatingFour-receipt.json) · [Klein-four compiler receipt](KleinFour-receipt.json) · [A₄ table](../direction-design-1.json) · [Klein-four table](../klein-four-design.json) · [Formal proposition](../kernel/DirectionCertificate.lean).

Each incidence mask is checked against every literal block membership. For distinct points the bitwise intersection of their two masks must equal a single power of two. The proof derives the position of this bit from its binary logarithm, then deduces that the corresponding physical block is unique. The last step transports the resulting theorem to the original table through definitional equality of its block arrays. [Single-bit lemma](SingleBitCertificate.lean) · [Boolean reflection](BooleanCertificate.lean) · [Block-level assembly](BlockCertificate.lean).

For a fresh replay place stock Lean 4.33.1 on PATH and run the following command from this directory. It generates 36 modules with row and pair checks, a complete finite-index case split and the final physical-table theorem, as well as per-module compiler output and SHA-256 digests. An explicit binary may be selected with `--lean`. The optional `--build` directory must be empty. The source generator reproduces all 44 native inputs recorded in each receipt.

```sh
python3 verify-shards.py AlternatingFour KleinFour
```

The physical 133-point geometry would have to supply a 66-direction design at each point and many compatible 13-point sections. The two theorems here establish the specified 66-point designs.
