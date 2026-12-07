# From a common interval to arbitrary independent translations

Let P be a nonempty finite set of pairwise coprime positive integers. Write h(P) for the least H such that every interval of H integer slots has distinct multiples, one per label d in P. Write u(P) for the least H such that independently translated integer progressions of steps d and lengths floor(H/d) always have distinct representatives.

    h(P) ≤ u(P) ≤ 2h(P)−1.

The upper guarantee also holds cyclically modulo h(P) and every multiple of h(P). In particular u for all primes through n and the prime interval matching function have the same order of growth. The prime-to-all equivalence in PrimeTransfer.md therefore also characterizes the original near-linear conjecture by this free-translate prime threshold. No claim of optimality for the factor 2 in the uniform threshold comparison is made.

## A one-row folding lemma

Fix d≤h. In [0,h) the fibres F_s={x∈[0,h):x≡s mod d}, 0≤s<d, are ordinary residue classes within the slot set. On the circle of order h, a progression of difference d with floor((2h−1)/d) terms contains one entire F_s. If d divides h, h/d terms already suffice.

If h=ad+b with 0<b<d, consider an infinite walk by step d on the circle. Between consecutive wraps it traverses a whole class F_s in increasing order. Its run length is a+1 if s<b and a otherwise. The next starting residue is s−b modulo d. A proper subsegment which meets at least three runs contains the entire middle run. If a subsegment meets at most two runs and contains neither complete run, its length is at most their combined length minus two (or at most max length minus one if it meets one run). When 2b≤d, two successive runs cannot both be long since s<b implies s−b mod d≥d−b≥b. In that case 2a terms suffice; when 2b>d, 2a+1 terms suffice. These counts are exactly floor((2h−1)/d). The case b=0 follows by periodicity with period h/d.

In fact when b>0 the stated sufficient term count is the least one for this specific fibre-containment conclusion. For 2b≤d choose the pair of consecutive runs starting at 0 and d−b; their lengths are a+1,a. For 2b>d choose the pair with the same starts, both long. Delete the first term of the first run and the last term of the second. What remains omits an element of each run, and can contain no other fibre because the two fibres are disjoint. Its length is one below the bound. If a=1 and the second run is short it is deleted in full, which leaves the same conclusion.

## Simultaneous use

The one-row lemma lets us retain one ordinary fibre for every row after reducing independently chosen progressions modulo h=h(P). By the Chinese remainder theorem there is an integer z with z≡−s_d modulo each selected label d. The eligible offsets for d in the common interval [z,z+h) are exactly its chosen F_(s_d). By definition of h(P) these admit distinct representatives. They are distinct residues modulo h, so they lift to distinct representatives in the original progressions over the integers or over any cyclic group whose order is a multiple of h. Conversely each ordinary H-slot interval contains at least floor(H/d) consecutive multiples of d. The free-translate condition at H gives the interval condition at H.

This proof sharpens the one-wrap alignment mechanism used in PrimeTransfer.md for this variable-length model. It does not assert any analogous CRT alignment for a family of arbitrary composite labels with shared prime factors.
