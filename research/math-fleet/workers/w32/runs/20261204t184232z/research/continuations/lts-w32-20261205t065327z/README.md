# Nonperiodic multiblock masks, generation 6

Research-only; no asymptotic claim. The new exact search removes the previous antipodal orbit restriction. On the square {0,...,L-1}^2 take arbitrary masks, first of opposite parity and then with no parity requirement. An edge is allowed exactly when its positive integer squared distance has at least two split-prime blocks and the product of all distinct tagged prime divisors is at least d. The blocks are [5,13], [29,61], [101,241], [401,997]. A complete biclique tests every cross pair including mixed pairs. No period completion, rounding, or scalar-envelope-to-actual-palette inference is used.

The Python bit-mask search was executed for all eight scopes. Each row lists the maximum balanced population within that finite graph, the exact number of ordered maximum bicliques (fixed parity sides when applicable), and the least actual palette size among maximum bicliques, both unrestricted and gcd-one. The recursion explores increasing first-side indices; the intersection is exactly their common neighbors, and dropping a vertex when the common set cannot retain t neighbors is necessary. At a leaf every t-subset of the common set is enumerated. In the unrestricted graph loops are absent so a biclique gives disjoint masks. Exhaustion at t+1 certifies the maximum only in the stated finite graph.

| parity | L | d | edges | max t | ordered maxima | min actual palette | min gcd-one palette |
|---|---:|---:|---:|---:|---:|---:|---:|
|opposite|17|145|1624|3|256|4|5|
|opposite|25|145|13104|4|7226|2|4|
|opposite|33|257|34400|5|336|8|8|
|opposite|25|257|6792|4|16|7|7|
|opposite|33|505|21024|4|15020|2|3|
|unrestricted|17|145|3440|3|512|4|5|
|unrestricted|25|257|15368|4|32|7|7|
|unrestricted|25|505|4528|3|256|5|5|

For L=33,d=505 the exact primitive four-per-color witness has complete squared palette {505,533,565}; the multiplicities are 4,8,4. Every norm hits two blocks: 505=5*101, 533=13*41, 565=5*113. The three blocks are all necessary for the specified two-block certificate. This is not a new record for the unrestricted F(4); it is a primitive two-hit example. At L=33,d=257 the maximum is five per color and the least actual palette has eight norms. The complete coordinate lists and exact integer multiplicities are in witnesses.json.

Independent computational cross-check: review.py rebuilds the prime blocks by trial division, reverses the sides, represents neighbor sets by Python sets, and counts completions via binomial coefficients rather than enumerating final subsets. Actual execution gave 21024 edges, 15020 K4,4, zero K5,5, and independently checked the complete 16-pair primitive spectrum. This is an alternate computational method by the same worker, not independent human review. The saved search combines the two executed scripts and replaces the explicit prime lists with the independently reproduced identical lists.

The masks are extremely sparse relative to the square and to the CRT period, but the maximum balanced populations found under these strong cover restrictions are small. These results neither establish a uniform lower bound nor provide a scalable balanced construction. Increasing the divisor cutoff can reduce population much faster than the palette. No claimed novelty based on site classification. No root submission.
