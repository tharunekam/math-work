# A separate witness with a global upper bound

Fix c>0 and 1≤h(x)=o(log x). The construction of controlled-spacing.md can be made to satisfy

    limsup_{n→∞} r_A(n)/log n = c,            liminf_{n→∞} r_A(n)/log n = 0.

The same A has r_A(n)/log n→c uniformly on each prescribed subpower-width window [X_j,X_j exp(h(X_j))], with log X_{j+1}/log X_j→2. This is a different set from the dense-interval witness of almost-quadratic-windows.md. It supplies an all-integer upper estimate even in the gaps.

Retain the parameters and notation of controlled-spacing.md and subpower-integer-windows.md. For the finite Bernoulli quotient B⊂[0,R], in addition to the two-sided estimate on Q−1≤q≤R impose

    r_B(q) ≤ (π+o(1))λ for all 0≤q≤2R.

To justify this simultaneous choice, q≤sqrt(λ) has at most sqrt(λ)+1 possible first summands, so its count is o(λ). At larger q, truncating the allowed indices to [0,R] and clipping the probabilities at 1 can only decrease the expected off-diagonal sum. The unclipped bound is λ times the arcsine Riemann sum for q≥sqrt(λ) and is at most (π+o(1))λ uniformly. Restoring the endpoints and correcting the diagonal costs O(1). At one target distinct unordered off-diagonal pair events are independent. The upper-tail form of the Chernoff bound costs at most exp(−Ω(η²λ)) for additive error ηλ, using only this uniform upper bound on the mean, with the η chosen in the original proof. A union over 2R+1 targets is affordable since η²λ/log R→∞. For q>2R, r_B(q)=0.

Let S=D+MB be the full finite stage. The exact no-carry/one-carry formula bounds its ordinary ordered count by

    r_S(n) ≤ (c+o(1)) log M   for every n.

Here λμ=(c/π)log M and the cyclic count is uniformly μ(1+o(1)). The same formula for q=0, or direct enumeration, gives r_S(n)≤r_D(n mod M)=(1+o(1))μ when n<M. The missing negative quotient has count zero. Truncating or removing elements preserves both upper bounds.

Freeze through Y, choose Y<p<2Y, and add the stage only above Y as in controlled-spacing.md. At any target n the total number of ordered mixed pairs between the frozen prefix and these additions is at most 2|S∩[n−Y,n]|≤8KL. The interval meets at most two aligned strips of length p after restricting to nonnegative indices, and each strip contains at most 2KL possible residues of the lift. Thus this mixed term is o(log Y).

Write Y_j for the endpoint frozen after stage j and M_j for its period. Eventually Y_j>2Y_{j−1}. For Y_{j−1}<n≤Y_j there are two cases. If n>2Y_{j−1}, all pairs are current-stage self pairs or mixed with the old prefix. For n≥M_j use log M_j≤log n and the first upper bound; for n<M_j use μ_j=o(log Y_{j−1}). If n≤2Y_{j−1}, two new entries cannot sum to n. The old contribution consists of self pairs from stage j−1 and its mixed pairs with the prefix through Y_{j−2}, since n>2Y_{j−2}. Their upper bounds apply as just described, now with index j−1, and the new mixed term is still o(log n). Thus limsup r_A(n)/log n≤c. The prescribed windows give equality.

In fact both the fresh self bound and the mixed bound are o(log n) uniformly for 2Y_{j−1}<n<M_j, throughout a low-count interval inside the new frozen horizon. The choice n=3Y_{j−1} belongs to it for all large j, which proves the claimed liminf. The vanishing subsequence is the unresolved lower-bound obstruction in this particular construction. All statements in this note are ordinary mathematical proofs.
