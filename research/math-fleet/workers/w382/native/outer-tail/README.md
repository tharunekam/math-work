# Fourteen occupied sites at the outer end of a 90-site interval

Use zero-based physical coordinates. Hold a progression-free 20-point right half, with fourteen of its points in sites 67 through 89. There are 8,445 such right halves. An exhaustive search found zero that extend to a 21-point left half. Exactly 69 extend to a 20-point left half, in 175 distinct ways altogether. All 175 physical 90-bit words are recorded in `balanced40.json`.

Run `node verify.mjs` in this directory. The replay enumerates the twelve extremal masks on 23 sites, regenerates the 8,445 right halves, and checks both cardinality thresholds. For every positive 20-point fibre it enumerates all solutions, verifies each complete board directly for all common differences and compares the recorded list. The two decision passes visit 862,903 and 2,991,450 search nodes, respectively. Counts use oriented right halves.

The Lean sources concern a related reduction. They classify fourteen-point 23-site tails and give a sufficient, computable upper-bound test for arbitrary held left sites when at most six of the first 22 right sites remain available. The numerical classification of the opposite halves above still needs a kernel coverage proof. The expectation is an ordinary stock Lean check of the reduction before it is used downstream.
