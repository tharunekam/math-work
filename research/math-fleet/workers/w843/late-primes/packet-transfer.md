# A finite sieve packet yields a general one-prime recurrence

Take a set S of primes at most z, with product M coprime to 2p. Suppose one residue per q in S covers every row index from 0 through k−1. The assignments in that seed packet are fixed. The assignments in the original covered interval are arbitrary.

For a start u, each set of assignments defines one simultaneous residue modulo M by the Chinese remainder theorem. The affine map j ↦ u+2p(j+B) permutes the residues modulo M, where B is the seed residue. Consequently a positive index j at most M translates the entire packet into the old sieve. If u is an old surviving site, this packet cannot contain coefficient M, because u+2pM has the same residues as u at every prime of S. Hence j+k≤M. These statements are uniform in u and in the old assignments.

Writing G=Y(z)+1, suppose p is the only new prime and G<2p(k+1). Old survivors inside a newly covered interval can occur only on one row of stride 2p. They cannot jump over the translated packet, since that would leave an old gap of at least 2p(k+1). Their diameter is therefore at most 2p(M−k−1), and Y(x)+1≤2G+2p(M−k−1). The 3-and-5 calculation in WheelComponent.lean uses every forbidden block within the cycle to sharpen the generic constant.

The integer replay enumerates every seed residue, unit starting offset and invertible stride for periods 3, 15, and 105 after normalizing the target CRT residue to zero. It checked 205,636 translated packets and 302,532 individual sites. The generic theorem does not assume a fixed finite wheel. Its stated size bound depends on the modulus of the supplied packet; this comparison does not settle the near-linear asymptotic problem.
