# The rank-44 search omitting 29

Each shard checks a disjoint interval of CRT phases for the seven forced odd primes through 19. The checker first bounds the sum of the best residue occupancies. A branch then fixes or skips each eligible prime. The compulsory row for 23 must hit at least two currently uncovered sites. Once selected, it and each assigned earlier row retain at least two potential private sites in the 307-site interval, by the replacement proof at worker 9df83e0b. Every other selected row needs at least one private site by H(43)=610. The calculations at rank 44 through prime 23 are in the existing research PR #552 head 527e5a36.

Use `node search.mjs LOW HIGH PER_PHASE_NODES`. A recorded unresolved phase reached the specified search budget. Every nontrivial completed phase has its exact state count. Only a full set of resolved shards would exclude 29. A positive result instead requires direct verification of every core and singleton row in an explicit covering.
