# Full 2/5 compact encoding architecture

The concrete new-vertex data encoding and its current source dependencies total
424,414 bytes before removing duplicate imports. The stock limit is 524,288
bytes. The remaining 99,874 bytes cover final theorem applications and further
repairs. This is a measured source-size result, not a Lean acceptance or a
kernel-runtime bound.

The immutable initial encoding manifest records 424,029 bytes before the narrow
Half real-definition repair. Its bytes remain unchanged. The separate current
source manifest binds the repaired dependency hashes and updated size.

## Exact scope and provenance

Original donor/certificate work retains W9061604, W160, W17, @AmfixXx and
@sanchan credit, including original commit cab699ae1168696a0bef6ff3be234429737df6b2.
The full target is `SparseOn true (ImageRegion (3 : Fin 4))`. It retains the
original donor relation, all nonnegative normalized weights, the original
independence bound 2/5, and the alternate heavy image domain. No order,
symmetry, or branch premise is added to the final target.

The new exact-vertex packet is c8e077ab4a307349f6fe6da8dc02903334de969418cebc823b5cbe8bfd4df9c2.
The original complete packet 41d8685bd4a57ec21a620766a95a6bf8c7588ca3f3c7962e13a37101fcad0943
is retained unchanged. The generator checks that every retained product,
square, and half is an original column, with capacity duals unchanged, and
that the entire signed branch tree is identical. All 1,694 leaf/path hashes
and full-rank zero-equation descriptors are bound to the vertex report.
Both whole-domain Fraction checkers have accepted the new packet; their
separate receipt is under search/full-2-5/vertices-verification. This does not
establish Lean acceptance.

## Ordinary pure Lean pipeline

`Encoding.decodeBase85` maps an ASCII85 alphabet that excludes quote and
backslash to ordinary natural-number bytes. Four magic bytes E128 and a
little-endian body length bind frame boundaries; trailing Base85 padding is
outside that length. The frame has byte-aligned sections for counts/widths,
capacity duals, mask/pivot pairs, half descriptors, split-mask dictionary,
preorder tree, leaf counts, product indices, half indices, square normals,
and zero-residual equation masks.

Fixed-width bit reads and unary/Rice codes decode all records. Products use
triangular sorted-pair ranks and per-leaf Rice parameters. Square normals use
either thirteen signed Rice values or a 54-bit base17 integer. Both methods
preserve the exact signed thirteen-coordinate vectors. Every zero-equation
mask uses 91 bits in lexicographic i<=j order. Parsing is total and bounded;
there is no general compressor, custom elaborator, native decision, or IO in
the Lean decoder. The Python generator independently reverses every data
section and Base85 framing and requires exact equality.

`Encoding.instantiateTree` traverses the complete raw tree. At a leaf it builds
a `Leaf r` template with exactly the decoded geometry/duals, then calls
`reconstructedLeaf s g template zeroMask`. At each branch it appends the actual
indicator normal and beta 20 on the left, and their negatives on the right.
This preserves original dual/product path indices. Public `decodeTree` starts
with exactly 21 base rows. Malformed parsing returns an empty leaf with zero
denominator. The final CheckTree proposition must still accept every actual
decoded/reconstructed leaf; no decoder result grants a proof on its own.

`Reconstruct.basisMatrix` forms the selected zero-residual equations from the
existing integer residual columns: 25*symProd of scaled facets,
40000*symProd of square forms, and 40000*energy2 of half witnesses, with RHS 3200.
It divides each entire augmented row by its gcd and appends half-weight sum 1.
Variables are products, squares, halves. The pure integer Bareiss/backsolve
computation returns common-denominator natural weights, or a denominator-zero
failure. Its algorithm is deliberately outside the soundness argument:
`CheckLeaf` verifies the reconstructed data before `leaf_sound` can be used.

`Tree.tree_sound` discharges both signs of every split by real linear order.
`Domain.d1Sparse_of_core` transports the resulting homogeneous thirteen-coordinate
statement into the exact original fourteen-coordinate donor semantics, using
its original 2/5 independence hypothesis. It supplies no extra alpha premise.

## Concrete size measurements

The initial complete reversible varint representation was 923,572 bytes;
its decimal Lean data literal alone was 2,075,191 bytes. Replacing only the 504
already-unique faces still needed 656,607 bytes after measured XZ/Base85 and
generic dependencies, excluding the decompressor. That representation could
not meet the cap.

The final all-vertex fixed-bit/Rice frame is 267,498 bytes. Its escape-free
ASCII85 literal is 334,375 bytes and the generated data module is 334,802 bytes.
Current dependencies, including original donor code, generic soundness, tree,
domain, arithmetic, reconstruction and decoder, are 89,612 bytes. All figures
are raw UTF-8 source bytes, not gzip sizes.

## Remaining verification

The generated EncodedData module only defines the payload and decoded tree;
it does not yet assert `CheckTree`. The pure decoder, arithmetic/reconstruction
and complete tree require strict hosted compilation, fresh kernel replay,
source/type binding and standard-axiom checks. In particular, 1,694 exact
Gaussian eliminations may be expensive in the Lean kernel even though the
source fits. The arithmetic probe and generic conditional prototype remain
separate gates. No full donor or registered root theorem is claimed here.

The two older sizing scripts transparently read the exact retained gzip if the
large raw basis report was retired. Decompressed bytes are still SHA-checked.
