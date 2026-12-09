# Membership of every allowed 14-bit E107 word

The original predicate requires bit 6 to be one and bit 7 to be zero. An allowed word below 16384 therefore has a unique representation

    w = 256 * hi + 64 + lo,   hi = w / 256,   lo = w % 64.

The low and high digits each contain six bits. The prohibition on three consecutive ones leaves an additional low boundary condition: bits 4 and 5 cannot both be one because bit 6 is one. The prohibition on four consecutive zeros leaves an additional high boundary condition: bits 8, 9 and 10 cannot all be zero because bit 7 is zero. Every other nonautomatic run constraint lies within one six-bit digit.

The two half-digit tables contain 30 low words and 33 high words. Lean proves each list by filtering all 64 six-bit digits against its precise local predicate. It then verifies that the original validWords array, with its original ordering, is exactly the high-major Cartesian product. There are 990 entries. The proof derives both local predicates directly from the original Allowed definition.

The named theorem validWords_ordered_product records both list lengths, the array size, and the full ordered-product equality. The named theorem word_mem_of_allowed gives membership of every bounded word whose original decoded sign structure satisfies Allowed. Its wordAllowed predicate is exactly decide (Allowed (signsFromWord w)). The argument uses two 64-element checks and a single comparison of the resulting product to the original array.

E107WordMembership.lean uses Init and includes byte-identical copies of the candidate's Signs, Allowed, decidability instance, and validWords declarations. word-membership.inc contains the declarations to insert after validWords in OMA.E107CompactProof. make-product.py checks the candidate hash, regenerates the two tables and produces both files. The input and output digests are in product-input.json.

From this directory, the following command compiles the source with warnings as errors, verifies the object with the separate stock kernel checker and audits both named declarations.

    python3 replay.py /path/to/lean-4.33.1-linux

Supply --candidate /path/to/proof.lean to regenerate the source first. The command records statuses, digests and complete axiom outputs in receipt.json.
