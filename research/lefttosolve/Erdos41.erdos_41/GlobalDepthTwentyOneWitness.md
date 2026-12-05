# A 21-term B₃ row of cubic price 5284/4913

The explicit increasing row in GlobalDepthTwentyOneWitness.lean gives an unrestricted upper bound for the optimum over all 21-term normalized B₃ rows. Its largest ratio of an entry to its one-based rank cubed occurs only at rank 17. There are 1771 unordered triple sums, allowing repeated entries, and every sum occurs once.

The independent verifier checks every triple and compares all 21 ratios by exact integer cross-multiplication. Starting from this row and fixing its initial zero, we also exhausted every strictly cheaper 21-term row at Hamming distance at most seven. Any such row has to change rank 17. The replay selects the other changed sites, then enumerates all values allowed by the strict rational bound, the fixed neighboring entries and the B₃ collisions. The uniform search is finite and exhausted all 27132 eligible seven-slot subsets. The stated global result is an upper bound. The seven-slot search establishes a local minimum only.

Run `node verify_global_depth_twentyone_witness.mjs` and `node verify_twentyone_seven_slot_isolation.mjs`. The local isolation output records distinct search nodes and eligible subsets at each distance. The Lean source has separate obligations for B₃, order, length, and the rational price.
