# Sparse traversal at the rank-twelve deadline

At the deadline aᵢ≤floor(667i³/1331), the exact one-copy collision mask leaves few choices for the two-copy test. Two independent orderings of the set bits agree on all 2,736,690 partial rows with first term zero. The complete traversal reaches exactly one 12-term row, [0,4,7,27,32,93,137,212,355,500,667,864]. The calculation in verify_rank12_sparse_bits.mjs compares both candidate lists at every node, before implementing the two-copy exclusion. Its full per-rank counts are in rank12-sparse-traversal.json.

The former binary interval traversal performs 17,300,348 nonempty internal splits over these rows. Removing the highest set bit repeatedly requires 3,032,611 set-bit visits. Both numbers are operation counts. A runtime improvement in Lean requires a separate timing measurement. For example, the 761,799 rank-nine rows have only 72,994 individual one-copy candidates between them, spread over 640,082 nonempty binary internal splits.

FrontierSparseBits.lean implements the highest-bit traversal with the existing finite mask as input. At each step it checks the index log₂(m) and replaces m by m modulo 2^log₂(m). Its proof transfers successful coverage to the existing allBits interface. FrontierSparseCached.lean uses the identical twelve cached collision coefficients and retains the original beyond-ceiling fallback. The certificate theorem allows a successful sparse checker to discharge an existing FrontierCachedSearch.run goal.

The JavaScript enumeration is complete. Both new Lean modules are staged for pinned kernel replay. The separately generated rank-twelve kernel proof is still being checked, so this enumeration supplies no full rank-twelve Lean receipt.
