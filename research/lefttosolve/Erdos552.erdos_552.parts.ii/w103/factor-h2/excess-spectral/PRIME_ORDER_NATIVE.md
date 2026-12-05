# Prime-order native certificate

For any prime p and any simple k-regular quadrilateral-free graph on p vertices, vertex-transitivity of its actual zero-common-neighbor relation forces k ≤ 2. For k > 2 the cardinality of its full leave automorphism group is prime to p. Degree eight at orders 101 and 103 is covered by separate kernel declarations applying the original graph type directly.

The natural divisor characterization of primality occurs in `PrimeOrderObstruction.degree_bound`, including p = 2. `PrimeTransitiveLeave.group_order` treats odd primes greater than two. Its enumeration hypotheses ask for a duplicate-free list containing every leave automorphism. `PrimeRelationAutos.enumerate` constructs exactly such a list.

`PrimeSquareRigidity.square_root` handles a loopless p by p matrix over F_p with nonzero constant column sum and cyclic square. The proof counts rotated walks, eliminates a trace-zero projection, and recovers the matrix from a power of its square. The broader signed integer matrix result under a single trace condition in PRIME_CIRCULANT.md has a paper proof. The present kernel proof uses a zero diagonal and coefficients in F_p, which suffice for the graph result.

`PrimeCauchy.cauchy` and `PrimeRelationAutos.divisible` give the prime-order cyclic labeling without an external group-theory axiom. The kernel checks the adjacency and leave identities, graph relabeling, and unique common neighbors. The attached audit lists the standard logical axioms of nine final declarations. It has no imported conjecture or admitted result.

At both sample orders regular C4-free graphs of degree eight do exist. The obstruction pertains to their leave symmetry. The unrestricted near-square missing-order condition for Erdős 552(ii) remains open.

For every fixed square-band offset c and threshold K, `PrimeScheduledLeave.band` produces an even k ≥ K and a prime p in [(k+c+1)²,(k+c+3)²) for which no k-regular C4-free graph has transitive leave. The argument assigns the scheduled degree using the integer square root of an arbitrarily large prime. It imposes no assumption on prime gaps within a band fixed in advance.
