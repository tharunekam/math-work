# Exact simultaneous coverage for all seven free-coordinate subsets of Lucas order 6409

The primitive quotient has precisely the two prime factors in 2532f2165d6910b9b9ef7e97093053abc918b878. Write D=6409=13·17·29. For each nonempty free subset let n be its product and c=D/n. Fix each original ordinary and squared index modulo 2c, with the ordinary index even and a fixed parity for the squared index. The remaining n² ordered pairs form one cell. For any integer target take the union of the index pairs killed modulo the two primes. The table gives the maximum of this union over all fixed cells and all targets, separately in each parity. The two parities have identical maxima.

| Free product | Fixed product | Small-prime maximum | Large-prime maximum | Exact union | Pairs per cell |
|---:|---:|---:|---:|---:|---:|
| 13 | 493 | 4 | 2 | 6 | 169 |
| 17 | 377 | 4 | 2 | 6 | 289 |
| 29 | 221 | 4 | 2 | 6 | 841 |
| 221 | 29 | 8 | 2 | 10 | 48841 |
| 377 | 17 | 12 | 2 | 14 | 142129 |
| 493 | 13 | 16 | 2 | 18 | 243049 |
| 6409 | 1 | 308 | 6 | 314 | 41075281 |

The numeric denominator follows from n choices of each free index. The two congruences for the target can be prescribed independently by CRT because the event primes are distinct. The index pairs themselves remain coupled: an overlap must be counted once. For fixed small residue a and large residue b the objective is count(a)+count(b)−intersection(a,b).

Within each cell let A and B be the maximum multiplicities for the small and large primes. It suffices to consider the B+1 most frequent small residues and the A+1 most frequent large residues (or all of them when fewer). Indeed a fixed large residue b meets at most B distinct small residues. Among its B+1 most frequent choices at least one has zero intersection, and that choice has count at least every omitted one. If all small residues were retained there is nothing to prove. Thus an optimizing small residue can be placed in this list for any b. Apply the same argument in the other coordinate with the retained optimizer fixed. Evaluating all intersections of these two short lists yields the exact cell maximum. Ties can be resolved arbitrarily.

The plain Node replay lucas-6409-intermediate-fibres.js stores full small-prime integer counts; in the large field, it multiplies and reduces all entries exactly, locates modular wrap by binary search, and uses 53-bit keys for grouping. It checks equality of the original full modular residues for every repeated key. It then reconstructs the extremal large residues without truncation for the intersection count. Each of the six proper free subsets accounted for all 41,075,281 original pairs in each parity. The full subset was independently enumerated with 64-bit fingerprints and every repeat compared at full modulus, with CRT extremizers explicitly replayed in 3e19c9c3d02844e5d9fd14a697e2c37207d18e47. The per-cell histogram and the six companion JSONs permit exact replay for each fixed slice. These capacities concern the entire mode-one two-prime factor of the {13,17,29} support. They can be used whenever the indicated coordinates remain free.
