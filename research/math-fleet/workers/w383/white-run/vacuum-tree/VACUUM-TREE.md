# Preimages of the all-white row and white center runs

Write F for Rule 30 on the full bi-infinite binary shift. After 20,000 iterations, exactly 24,215,042 configurations have evolved to the identically white row. All are spatially periodic with primitive period dividing 96. Excluding the white row itself, none contains 24 consecutive white cells. There are 27 rotation classes of solutions that first reach white exactly at time 20,000. This is a finite exhaustive computation. Preimage enumeration by de Bruijn graphs is classical (Erica Jen, Scaling of Preimages in Cellular Automata, and predecessor discussions in the Wolfram Rule30PrizeKit); no priority claim is made for that method or for the numerical counts.

## Completeness on the infinite line

For an output bit y_i and predecessor pair s=(x_i,x_(i+1)), the predecessor pair one site to the left is deterministic:

    T_c(u,v) = (c XOR (u OR v),u).

For a known periodic output word of primitive length m, attach its spatial phase to these four states. A bi-infinite preimage must lie on a cycle of the resulting 4m-state functional graph, since it has arbitrarily long pasts in this finite graph. Conversely every cycle gives a valid preimage. Taking the m-step return map on the four states at a single phase finds each cycle once. A cycle of length q there yields a primitive word of length mq: a spatial period of its preimage must project to a period divisible by m in the output, and a return after fewer than q copies would contradict the least return of the boundary state. Distinct cycles give distinct rotation classes; images distinguish children of different parent rotation classes. The all-white word has just the white and black constant predecessors. Starting with all-black at strict depth one therefore traverses the whole tree exactly once, apart from the fixed white root. Adding each primitive length counts the distinct bi-infinite configurations, with the origin held fixed.

The source checks each generated word by forward Rule 30. It also enumerates *all* ring configurations independently by direct forward iteration at widths 3, 6, 12, 18, 21, and 24, and compares with the corresponding projection of the infinite-line census. These include all 16,777,216 states on the 24-cell ring, of which 5,378 reach zero and the latest first arrival is at time 147.

## Local inverse transport

For a periodic y, define D(y) to be the largest distance from a vertex to a cycle in the 4m-state functional graph. If an actual row coincides with y throughout [L,R], retreating by one time step gives agreement with *one* periodic predecessor on [L−1,R−D(y)], whenever the input interval is wide enough. Indeed, starting at its right endpoint, process D(y) output symbols. The resulting actual two-bit state lies on a cycle. Continue that cycle both ways to choose a globally periodic predecessor, and then use the deterministic left inverse for the rest of the interval.

Let B_t be the maximum accumulated D along a length-t ancestry path starting at white, and let G_t be the maximum zero-run length in any *nonwhite* full t-step preimage of white. Paths may stay at the white fixed point before they depart, an option explicitly included in B_t by the initial fixed-loop cost D(white)=2. Through t=20,000 the record has G_t=23 and B_t=487,469. The maximum observed one-step distance to a cycle is 97.

In a single-seed white center run beginning at age a with length n>0, let d be the distance to the first black on the right, and put m=min(d,n). The already checked finite profile gives all whites on [−m+1,d−1]. If t+B_t≤a, then

    m + 2t ≤ a + G_t + 1.

In the opposite case of this inequality, the t-fold retreated interval encloses the earlier leftmost black at −a+t and more than G_t consecutive exterior whites on its left. Its right endpoint is at least d−1−B_t≥−a+t. The reconstructed interval stays nonempty throughout: each D is at least one, and even the final worst-case interval has at least two sites. The selected periodic ancestor cannot be all white because of the actual leftmost black, nor can it contain that many exterior whites. This proves the bound. A nonwhite t-step preimage has G≤2t−2 (for t≥2), since a white interval shrinks by at most two per forward step and the last nonzero full predecessor before white is the all-black configuration.

Combining m=min(d,n) with the separately recorded 5n≤3a+2d+12 gives the unconditional, computable family

    t+B_t≤a  implies  5n+4t ≤ 5a+2G_t+14  (t≥1).

Consequently a proof that B_t=O(t^q) and G_t≤(2−ε)t for all sufficiently large t, with q≥1 and ε>0, would give a polynomial saving a−n≫a^(1/q) for every late white run. Linear B_t would give a white-run slope strictly below one. Both asymptotic inputs remain unproved. The independently established finite W383 single-seed bounds remain stronger numerically over the already measured range. This calculation addresses an inverse dynamical obstruction and supplies no density proof.
