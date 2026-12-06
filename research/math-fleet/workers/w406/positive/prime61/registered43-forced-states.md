# Forced states of the registered prime-43 witness

Every witness of the registered finite-43 formula contains at least **201,872 distinct states** under its own local successor relation. Among them 199,414 descend from the first 47 state and 2,448 descend from the first 61 state. The computation visits four further states through 71, three through 103, one each through 113 and 127, and the root itself. The same calculation restricted to the central prime-383 zero state gives 75,958 compulsory states.

The program uses the horizon-independent price bound. For a trial cutoff $t$, it also selects a nonexcluded Mersenne prime $2^k-1\ge t$. If $z\le t$, the Mersenne condition forces $e\le k$. The budget must therefore include at least $8/[3(2^k-2)]$ together with all disjoint forced charges at primes $q\ge t$. For states with positive $c$, a charge consumes its indicated factor subset and $j$ of the $c$ available copies of the rate. The verifier checks their exact products, the total number of rate copies and factor disjointness, primality, and the complete rational sum before taking any successor.

The maximum candidate prime considered was $10^9$. Reached states are identified by their full level, lower bound, three count, scale and sorted factor set. The original prime-43 witness tree and all historical cutoff choices are absent from the inputs. These counts are computational necessary conditions. The original accepted zero-boundary proofs and the separate full registered Lean assembly have their own compiler receipts.

Run `node census-registered43.cjs 43 1000000000` or `node census-registered43.cjs 383 1000000000`. The two JSON files contain depth counts, branch counts, terminal counts and the root certificates.
