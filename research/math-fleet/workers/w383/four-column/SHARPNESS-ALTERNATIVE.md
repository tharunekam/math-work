# A finite alternative for the four-column white-density constant

The local rule is \(L\mathbin{\mathsf{xor}}(C\lor R)). A black cell is true. Let (w_t) count white cells among columns 0, 1, 2 and 3, and let (W(N)=\sum_{t<N}w_t). The width-eight certificate on this branch provides an integer potential (0\leq\phi\leq15) with

\[
 d_t=\phi_t+7 w_t-\phi_{t+1}-11\geq0.
\]

Here the potential uses sites 1 through 7 in the corresponding time row. The accepted lower-bound receipt is fa85d8067a49dcd3f72bfe508a1fbc50d0d78366. This argument concerns genuine orbits on the integer line with any initial configuration. The single-seed center density is a different question.

## Exact alternatives

For each (K\geq8), form the finite directed graph on the (2^K) binary words occupying columns (0,\ldots,K-1). An edge is allowed when one update using some left and right exterior input produces the target word. Retain an edge in the tight graph if its integer slack (d) is zero.

1. If **some** width (K) has no directed cycle of tight edges, every length-(2^K) walk in the ordinary graph incurs positive total slack. Otherwise its (2^K+1) successive vertices would repeat and the intervening tight edges would close a cycle. Splitting the first (N) edges into complete disjoint blocks gives, for every true orbit,
   \[
     7W(N)\ \geq\ 11N+\lfloor N/2^K\rfloor-15.
   \]
   In particular its four-column asymptotic lower white fraction exceeds (11/28) by at least (1/(28\cdot2^K)). The same bound holds on any consecutive time segment.
2. If **every** width (K\geq8) has a directed tight cycle, a genuine whole-line orbit exists with zero slack at every time. For each (K), repeat one tight cycle forward to obtain a half-strip trajectory. For any fixed finite rectangle of nonnegative site and time indices, only finitely many restrictions are possible. Taking nested infinite subsequences and their diagonal gives a single space-time array on all nonnegative sites and times. Each interior update and each old and new width-eight potential depends on finitely many entries and therefore survives the limit. The unconstrained leftmost column extends to all negative coordinates by left permutativity. Explicitly (x(t,i-1)=x(t+1,i)\mathbin{\mathsf{xor}}(x(t,i)\lor x(t,i+1))) determines each successive new column. This construction is also available as the checked theorem ControlledRule30.whole_update.
   
   Every interval of (N) consecutive times then satisfies (7W-11N=\phi_{\mathrm{end}}-\phi_{\mathrm{start}}), of absolute value at most 15. Thus the white fraction actually converges to (11/28). Starting at a time when the bounded integer potential attains its forward-orbit maximum even gives (7W(N)\leq11N) on every prefix.

These cases establish an equivalence between equality of the optimal four-column constant with (11/28) and tight-cycle existence at every finite width. It applies whether the optimum was initially expressed as an infimum of orbit liminf or limsup frequencies. In the equality case one orbit realizes an ordinary limit with bounded interval discrepancies.

## A specific candidate and finite checks

There is a cyclic seven-row sequence for the first four columns, encoded least-significant bit at site zero, with row words (14,3,13,5,12,7,9). One period contains 11 whites. A finite-width viability computation fixes these seven words and lets the right exterior bit be chosen freely. For an allowed word at phase (j), retain it when there exists a legal successor still retained at phase (j+1\bmod7). The finite greatest fixed point is nonempty exactly when such an infinite trajectory exists at that width. Finite-state repetition then provides a cycle. Its total slack is zero because its length is a multiple of seven and its four-column mass is exactly 11 whites per seven times. Each of its individual edges is therefore tight.

The unrestricted-exterior existential check found survivors at every width 8 through 22. At width 22, 213252 of 1835008 phase-labelled words remain after stabilization at iteration 43. An independent control problem that requires the seven-row trace against **both** exterior bits has no surviving state through width 23. Existence of a genuine whole-line realization of these seven rows for all time remains open. The results for finitely many widths are insufficient for the all-width alternative.

The separately certified controlled upper (37/94) and fully kernel-checked (19/48) provide upper bounds on the genuine full-lattice constant. This finite alternative and the width enumeration are mathematical research notes and numerical evidence. No upstream registered proof or prize claim follows from them.
