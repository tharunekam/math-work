# Sparse antipodal-free codes: exact minimum tag count and physical optimization

Research only, follows NON-TEMPLATE-CODES.md.

For a same-family binary code C with no antipodal pair and |C|<=3, a template always exists. For a singleton choose its value in any slot. For two or three distinct words, choose one matching coordinate for every unordered distinct pair. Any two chosen pairs intersect in a word (the triangle property for at most three vertices); therefore if their chosen coordinates coincide, their required values agree. Extend the resulting partial assignment arbitrarily. Every off-diagonal pair is covered and every diagonal is covered by an incident pair. The empty family is vacuous.

At four words the obstruction is possible: C={4,10,9,7} in low-bit-first notation. It has no antipodal pair. The pairs 4,10 and 9,7 each differ in exactly three bits (xor=14), hence force the remaining bit (bit zero) of a template to be respectively 0 and 1. This proves the sharp minimum four, not just an exhaustive-search result. The same proof of sufficiency for <=3 applies to any number of binary slots; the explicit counterexample uses four.

Exact enumeration of all 3^8=6561 antipodal-free subsets (including empty) shows the following non-template counts and min/max signed difference syndrome counts by size:
    size count min max
    4    24    13 13
    5    208   21 21
    6    480   27 31
    7    448   33 39
    8    152   39 47
Independent recount enumerates all 65536 subsets and discards those containing a complementary pair, then enumerates the 81 possible signed difference patterns and tests realizability. It reproduces the table exactly. Hence equal-quota k-block four-tag codes have vector difference lower bound (2q-1)*13^k, not a scalar palette bound until divided by a norm multiplicity bound.

Physical test: use two minimal four-word families rather than two eight-word families, so 16 tag cosets rather than 64. Repeat 108 trial constructions at the same three prime systems and n=32,64,128; all 108 are primitive and have a two-edge no-template certificate in BOTH blocks. One round of exact greedy coordinate exchanges from nearest 3n eligible points, freezing both endpoints of the two saved witness edges per block, preserves the non-template certificates and all mixed pair coverage. All nine winners improved. Best actual palettes are 503,1482,3616, compared to 714,2413,6960 for eight-word families. Neither meets the compact grid or previous two-prime complete-cover benchmarks. The optimization is local and the pool/offset choices discretionary; no asymptotic gain proved.

Independent BigInt subtraction reproduces 64512 cross pairs, all nine winning histograms, gcd-one spectra and all 18 explicit two-edge witnesses (36 edge checks). First experiment had 774144 pair checks, sparse experiment has 838656 including optimized winners; both use complete cross-pair histograms and independent arithmetic within the source, not upper envelopes. The independent audit adds 64512 pairs for each of the two sets of nine winners. No external reviewer or new kernel verification available.
