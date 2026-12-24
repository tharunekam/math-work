# Three periodic Type-I prefilters

For p = 278460k + 1, a witness (a,d,f) found at r = k mod Q remains valid for all k in that residue class if 5ad divides both 278460Q and 278460r + 1 + f. The Lean source proves this by lifting the two quotient witnesses and checks each zero bit in the masks for Q = 3850, 1936 and 3875 against an explicit positive family. The three lists use 41 distinct families.

Over a complete period of 52,514,000 consecutive k, the union covers exactly 46,553,136 indices. The same 41 families cover 12,606,796 of the 13,736,975 canonical mask survivors through 10^19, leaving 1,130,179 positions including 1. The residue test is a potential early exit for a finite kernel checker. It does not modify the submitted or currently running original certificates.

Run `node replay.mjs R2.lean families-1e19.json residues.json arithmetic-completion.json`. The program verifies every one of the zero and one bits, counts the full natural period directly and via compatible CRT residues, and checks the ordered SHA-256 index digest of every finite shard before tallying it.
