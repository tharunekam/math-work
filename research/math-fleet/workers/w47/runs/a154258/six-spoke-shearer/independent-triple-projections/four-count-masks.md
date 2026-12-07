# Simultaneous ordinary and squared Fibonacci phases at every nonempty triple mask

Fix one prime, a nonempty set of free coordinates on its three-prime support, and two opposite squared phases j,k. Write C for the product of the fixed coordinates. A stored point [A,B,A',B',r,c,d] describes one common residue modulo the prime. The first two counts use phase j and t≡c mod C, and the last two use phase k and t≡d mod C. Within each pair the ordinary Fibonacci indices run through phases 2 and 4. The two fixed classes may be selected independently. Thus the tables also bound every choice obeying further compatibility conditions in a six-coordinate application.

There are 147 tables over the seven period primes and seven masks. Each table is the complete set of coordinatewise undominated four-count vectors, with a witness for each. The 12,558 vectors can replace a relaxation that combines two separate ordinary-phase frontiers with an opposite-phase frontier for their sums. For all 225 primitive nonnegative weights in {0,1,2,3}^4, there are 26,183 strict improvements in 33,075 comparisons with that relaxation.

For p=185641 on support (7,13,17), mask 6 frees 13 and 17 while fixing the coordinate modulo 7. In phases 0 and 3, weights (3,0,1,3) have exact maximum 64, compared with 90 using the earlier frontiers separately. In phases 1 and 4 the maximum for (0,3,3,1) is 52, compared with 68. Both estimates allow a different fixed class for each squared phase.

For a fixed residue and phase, discard any pair of ordinary-side counts dominated by another class pair at the same residue. The product of the two remaining lists contains every potentially undominated four-count vector at that residue. Take their union over residues and remove dominated vectors. This proves completeness under independent choices of classes. Restricting the ordinary alphabet for any orientation can only reduce its counts. A nonnegative weighted loss on a support can therefore be bounded by a linear search through its stored table.

The primary generator obtains the representative histograms from modular fast doubling and transports other phases by index reflection and the half-period identity. The independent verifier constructs each actual phase by direct Fibonacci recurrence, sorts every ordered match by residue and squared index, and checks all residues and all local count pairs against the published upper frontier. Direct summation at the recorded residue and fixed classes checks each lower witness separately.

Use `node replay-four-count-masks.js` for all seven primes, or pass a list such as `node replay-four-count-masks.js 185641`. Use `four-count-query.py` from Python with the free coordinates, the ordered opposite phases, and four nonnegative weights. Each prime is recorded once in seven-prime-fibers.json. When integrating the bounds, replace the prior allowance for that prime and retain the existing bounds for any other prime on the same support.

The independent sorted replay checked 14,382,039 residue/phase-pair/mask combinations and 44,466,543 local maximal-vector products. It recomputed all 50,232 individual counts in the published witnesses. See four-count-masks-receipt.json.

Run `node compare-four-count-masks.js` to reproduce all 33,075 directional comparisons against the prior exact frontiers.
