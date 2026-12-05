# Two dense parity supports in the 90-position interval

Let `e i = s (2*i)` and `o i = s (2*i+1)` for an original selector on positions 0 through 89. For each of the 2,892 known 23-point progression-free masks on a 45-position side, the certificate lists six to nine original progressions. Its purpose is to exclude every pair of masks drawn from this explicit catalogue.

For a fixed even mask `m`, retain a listed progression only when both even terms belong to `m` and its fourth term is less than 90. Its two odd terms specify columns of a bit matrix. Bit `t` of column `j` records whether mask number `t` contains odd position `j`. The intersection of two columns therefore identifies every catalogue mask that would complete that particular progression. The union of these intersections must have all 2,892 bits set.

The Lean checker reconstructs each original progression from its starting parity and odd difference. It checks the starting mask and validates every bit-matrix row against the corresponding explicit mask. A verified union then contradicts `Mixed e o 45` for any original selection containing both catalogue supports. Containment allows arbitrary additional selected points.

There are 8,363,664 ordered pairs and 19,090 progressions in the row certificates. The native generator verified their coverage. The generic implication from any valid row certificate to a forbidden original progression passed the Lean 4.33.1 kernel. The generated ground theorem is `Erdos142Interval90.CrossCatalogue.excludes`.

To apply this result to every selector with both parity populations at least 23, a separate theorem must establish that every such progression-free side contains a catalogue mask. The resolution proof graph and annotated CNF on the worker branch address that separate premise. The registered bound of 40 also includes the 21- and 22-point parity cases.
