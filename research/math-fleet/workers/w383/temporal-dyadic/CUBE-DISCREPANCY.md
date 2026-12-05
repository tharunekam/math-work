# Temporal dyadic motif and flip-degree criteria for the registered Rule 30 density

The sequence here is the actual single black seed at the origin. Write c(t) for its Boolean center, σ(true)=1, σ(false)=−1 and S(n)=∑_{t<n}σ(c(t)). The registered R1.H2 asks, for each positive integer q, for q|S(n)|≤n at all sufficiently large n. Both results below preserve the complete-prefix quantifier.

## An equivalent criterion

At site j, Rule 30 is the XOR of its three input sites and the product of the center and right input. Iterating the linear three-site part for 2^k steps leaves just the offsets −2^k,0,2^k in characteristic two. DyadicAnd.lean gives a finite recursion for the remaining Boolean gate D_k(t,j), beginning with the AND of adjacent sites. For t<2^k the two outside cells of the initial-time row are white by the light cone. Hence c(2^k+t)=c(t) XOR D_k(t,0). Put A_k(r)=∑_{t<r}σ(c(t) XOR D_k(t,0)). The exact identity S(2^k+r)=S(2^k)+A_k(r) holds for every r≤2^k. Summing the errors at dyadic endpoints as a geometric series shows that R1.H2 is equivalent to max_{r≤2^k}|A_k(r)|/2^k→0. This also covers prefixes that end inside a block.

## Sufficient unsigned degree concentration

For j<K, join t to its partner obtained by flipping bit j in its binary expansion. Let d_K(t) count the incident directions whose two temporal center values differ. Every such edge cancels its two signed contributions on a complete pairing block. At the endpoint of an arbitrary prefix there are at most 2^j uncancelled contributions in direction j. Thus

    |∑_{t<n} σ(c(t))d_K(t)| ≤ 2^K−1,
    D |S(n)| ≤ ∑_{t<n}|D−d_K(t)| + 2^K−1    (D≥0).

The second inequality is the triangle inequality after adding and subtracting d_K(t). If at each precision q one can choose finite K and D>0 so that (2q)∑_{t<n}|D−d_K(t)|≤Dn eventually, then R1.H2 follows. The actual edge status is also a spatially local recursive dyadic AND parity, with the two outer cells retained when inside the light cone. This condition is sufficient. Its required quantitative concentration has not been established for the single-seed orbit.

## Finite computation

cube-degree.mjs simulates the one-seed orbit from its Rule 30 update and separately propagates all spatial AND gates for each dyadic jump. At every tested edge it checks the gate against its direct temporal color difference. Through the full 15-dimensional time cube (32,768 time points), the signed center excess is 282, the maximum absolute prefix excess is 419, the complete signed incidence flow is zero, and the largest absolute prefix incidence flow is 486. The absolute doubled-degree error ∑|15−2d| is 103,422. Successive greedy disjoint matching in all fifteen coordinate directions leaves 3,318 vertices unmatched. The JSON gives every prefix-cube census and every matching stage for K=5 through 15. This is finite evidence, with no extrapolation to an infinite orbit.

The strict checker loads the pinned registered reduction and audits each original declaration. Its pending status can only be upgraded from its captured exit, stdout, and axiom report. These sources do not prove the outstanding density estimate.

## Full-cube second moment and ordinary prefixes

Let N=2^K and h(t)=σ(c(t)). The cube adjacency operator gives Ah(t)=∑_{j<K}h(t XOR 2^j)=h(t)(K−2d_K(t)). With E_K=∑_{t<N}(Ah(t))², direct expansion and the bijection t↦t XOR 2^i give

    E_K = KN + 2∑_{i<j<K}∑_{t<N}h(t)h(t XOR 2^i XOR 2^j).

For n≤N, split K∑_{t<n}h(t)=∑_{t<n}Ah(t)+2∑_{t<n}h(t)d_K(t). Cauchy–Schwarz and the finite cut bound yield K|S(n)|≤√(nE_K)+2(N−1). For N/2≤n≤N this gives |S(n)|/n≤√(2E_K/(K²N))+4/K. It follows that E_K=o(K²N) suffices for the original quantification over all large n, even though the proposed two-bit correlation input only uses complete dyadic cubes. This is a sufficient analytic condition, with no established cancellation bound for this orbit.

two-bit-spectrum.mjs independently evolves the one-seed state using moving coordinates and stores one row at a time. For every K from 5 through 18 it computes E_K three ways: from adjacency values, from every signed two-bit autocorrelation, and by summing the squared Walsh coefficients weighted by (K−2·level)²/N. All three integer quantities agree (the transform also checks Parseval). At K=18 the signed two-bit correlations sum to −2,124 across 153 masks, E_K=4,714,344, the signed center excess at the full endpoint is 634 and the maximum absolute prefix excess is 751. The complete per-mask correlations and level weights are in two-bit-spectrum.json; the script checks integer precision.
