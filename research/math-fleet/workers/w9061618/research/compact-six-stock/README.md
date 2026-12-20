# Full rank-six certificate with row order and physical color hints

The prospective `H1` file is 458209 UTF-8 bytes. Its SHA-256 is `832f024e17fd23c4c511efd364f3cead9de4ae7316fa870f454a9b40ea4f17e9`. The registered parent is the proposed geometric reduction in `../stock-matching-reduction`.

The certificate starts from the empty ordered list. At each reached parent, it recomputes every admissible new mask, sorts the candidate masks, restores one row permutation per mask, reconstructs the incidence columns, and merges duplicate representatives. Each rank is compared independently to the original census root. The 15,542 admissible extensions through six need 37,112 hexadecimal digits of row-order hints. The geometric soundness proof uses the existing checked permutation helper and accepts arbitrary hints.

The 4,823 full physical palettes are in consecutive pages of sixteen families in lexicographic census order. Each model contributes digits for its ordinary blocks. Its twelve spokes retain their canonical labels. The numerical checker recovered 285,357 labels and compared 2,721,128 pairs of intersecting blocks. Its SHA-256 on the lexicographic sequence of complete physical color words is `acde3a5f920e25e8f3af10aa11990cc24ffba8d816cd241842fb2cf089195eae`.

```sh
node check-six.mjs certificate.json replay.json
cmp receipt.json replay.json
```

The workflow also reconstructs the child from the existing pinned prospective child, stages exactly the proposed parent, and runs the original stock checker. Numerical receipts are separate from native acceptance.
