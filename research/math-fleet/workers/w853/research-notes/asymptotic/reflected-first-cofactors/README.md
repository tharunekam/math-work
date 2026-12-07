# Natural first cofactors from two reflected forward sweeps

Let D_ij=|i−j| for 0≤i,j<n. This verifier computes its permanent and every first cofactor over the integers. It uses a separate method for completing an open cut, so comparison with the archived signed lag reports checks their individual geometric input through the same final aggregation.

Set a(v)=n−1−2v. Sweep a retained set of row and column vertices in site order with the row first at each site. At an opening vertex v put its stub in one of two colors. Color zero has opening weight 1, and color one has opening weight a(v). At a closing vertex w, choose an opposite stub. Its closing weight is −a(w) in color zero and 1 in color one. Summing the two colors gives a(v)−a(w)=2(w−v). Same-site edges vanish. Multiply the transition by the number of labeled opposite stubs in the chosen color. Hence every internal edge has its correct doubled distance after summing colors, including with missing rows or columns.

In a balanced layer let L(r,u,v) be the signed sum of partial matchings with r open row stubs, r open column stubs, and respectively u,v of color zero. The right half is swept in reflected site coordinates, starting from the right end. For an original left site p and right site q, their doubled distance equals

    2(q−p) = a(p)+a(n−1−q).

Therefore a crossing edge must have color one on precisely one side. For fixed left and reflected right partial matchings, exactly

    u! (r−u)! v! (r−v)!

compatible crossing bijections occur when the right color-zero row and column counts are respectively r−v and r−u. Every compatible bijection gives the product of its chosen half-edge weights. Summing over the colors recovers the original product of doubled distances for each completed matching. Consequently the exact glue functional sums

    L(r,u,v) R(r,r−v,r−u) u! (r−u)! v! (r−v)!

over r,u,v. Divide by 2 to the power of the number of matched edges. The rule holds with a missing row i and column j, i≤j, by making the cut just after j. In the left prefix skip row i and the putative omitted column j. Advance to the next candidate j+1 by processing column j and then row j+1. The rest, with no deletions, is an ordinary forward prefix of length n−j−1 in reflected coordinates. Reflection reverses the within-site tie convention, which changes only zero-length pairings. Transpose and simultaneous reversal give all other minors. Each partial layer is truncated only when there are fewer remaining opposite endpoints than stubs. The whole permanent can be recovered both at the midpoint cut and after processing every site.

The C++ implementation uses exact GMP integers. The signed intermediary is harmless because the proof sums finite labelled matchings. It checks integrality after dividing out the powers of two, both formulas for the whole permanent and all row Laplace identities. The independent subset enumerator checks individual minors, including the diagonal and possible small zero permanents.

From this directory run

    g++ -std=c++17 -O3 reflected.cpp -lgmpxx -lgmp -o reflected
    python3 subset.py
    node compare.js /path/to/w853/arithmetic 61 64

The last command supplies the resulting cofactor matrix to the original outward signed-lag aggregator, compares every field against the archived per-order JSON, and hashes the entire exact matrix stream. The aggregator and the accuracy proof for its trial Sinkhorn scale are separate prerequisites. Each JSONL receipt states the orders actually replayed.
