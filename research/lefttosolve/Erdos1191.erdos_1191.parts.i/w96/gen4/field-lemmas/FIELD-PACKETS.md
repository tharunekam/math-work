# Regular affine-graph certificates for the finite Sidon witnesses

The Lean source decodes an integer mark (x) using (d=(x+s)v), where (v) is the inverse multiplier and (s) is the rotation. Its field label is (d\bmod p). A regular mark must match the stored power of the generator at (d\bmod(p-1)). An independently indexed lift table returns (x+1) for the label. Positive table entries distinguish all retained lifts, including the mark zero. The power table includes its final wrap to one and is checked by successive multiplications.

For a regular pair, the raw coordinate of the integer sum with shift (2s) is the sum of the two raw coordinates. In the field this gives the sum of the labels, and exponentiation gives their product. The pinned W96FieldPairs lemma recovers the unordered pair even for a double. The proof applies the lift table to recover the integers.

A second table records one modular square root per square. Its completeness is checked by squaring once at every residue. For a proposed sum the executable rejection test consults the half-sum and product. It rejects if its square-root entry is missing, either candidate integer lift is missing, or their integer sum differs. The theorem `rejects_regular` proves that a true result excludes every regular pair. Each input mark also carries a checked index into a regular or exceptional list.

| Packet | Input | Regular | Exceptional | Regular pair sums covered by the theorem | Exceptional pair sums remaining |
|---|---:|---:|---:|---:|---:|
| Control | 7 | 4 | 3 | 10 | 18 |
| H10 | 1,025 | 991 | 34 | 491,536 | 34,289 |
| H15 | 32,769 | 32,527 | 242 | 529,019,128 | 7,900,937 |

The generator independently replays the extraction of each packed integer table and every row's ownership. Each workflow job regenerates its Lean file from the original JSON witness and byte-compares both the file and its receipt. The pinned Lean control job gates separate H10 and H15 matrix jobs. Each job records the immutable commit, source hash, compiler result and declaration axioms per module. At this research checkpoint, the packet-specific kernel receipts are pending. The complete Python field verifier independently checked the H15 exceptional sums. The generated Lean modules establish regular uniqueness, coverage and rejection soundness once accepted by the kernel. A further certificate must check each exceptional sum and its uniqueness to obtain the full finite Lean theorem.
