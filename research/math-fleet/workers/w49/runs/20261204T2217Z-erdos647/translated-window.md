# Translated arithmetic progressions and gaps between possible endpoints

Write a=log(2)/(1+log(2)). For every fixed D>0 there exist c,η>0 with the following property. Let H be sufficiently large and put J=⌊c(log H)^a⌋. In any H consecutive terms b+qt, with arbitrary integer translation b and positive integer step q≤exp((log H)^D), the number of terms n>J passing the first J actual divisor budgets is at most

    H exp(−η (log H)^a/log log H).

In particular the estimate is uniform even if the location of the interval grows arbitrarily rapidly relative to its length. Count integer multiplier positions; count only n>J so that the predecessors in the budget are positive.

To verify this, use the critical-window argument with L=log log H, even h nearest above 100J, z=H^(1/(4h)), and u=1/L. Each p in (J,z] coprime to q marks J distinct residues of the multiplier t: these solve b+qt≡i mod p for 1≤i≤J. CRT combines them with precisely the same one-unit rounding error in any translated interval of H multipliers. For the reciprocal cost of omitted primes p|q split at Y=(log H)^(D+2). Mertens' estimate bounds the cost on (J,Y] by log(2(D+2)/a)+O(1), uniformly for large H. Above Y the cost is at most (log q)/(Y log 2)=O((log H)^(-2)). The deterministic small-prime incidences count the J preceding consecutive integers of each n itself, independent of the spacing q of tested endpoints. Accordingly the identical moment estimate applies, with c chosen sufficiently small in terms of D. The total normalized CRT error is at most (h+1)(Jz)^h/H=O(H^(−1/2)). This proves the bound.

Among positive integers in any translated interval of length H this gives a consecutive block containing no full Erdős 647 endpoints of length at least exp(η' (log H)^a/log log H), for some η'>0. Terms n≤J add at most J exceptions to the upper bound. If S positions are possible, the other H−S positions comprise at most S+1 disjoint blocks. The largest block has length at least (H−S)/(S+1). The same conclusion holds in multiplier indices inside each progression covered by the theorem. For q>1 this gives consecutive terms *of that progression*.

These uniform gaps permit isolated full endpoints. The argument supplies no transformation from a single surviving endpoint to a cluster of such endpoints.

For a concrete logical limitation, the infinite set {2^j : j≥0} obeys all these same upper bounds. An interval spanning qH units can contain at most 1+log₂(1+qH) powers of two, from the minimum span of a set of distinct powers. This is O_D((log H)^max(1,D)), eventually smaller than the displayed upper bound. Adding any fixed finite cluster leaves that comparison valid. Thus the counting inequalities alone cannot distinguish the existence of isolated solutions from their complete absence.
