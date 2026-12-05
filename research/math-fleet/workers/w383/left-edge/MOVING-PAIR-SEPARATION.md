# Moving-edge temporal separation for the single-seed orbit

Let (x_t(z)) be the Rule 30 orbit of a single black cell at the origin, and let (z_j(t)=x_t(j-t)). The adjacent pair (V_i(t)=(z_{i-2}(t),z_{i-1}(t))) has two permanent boundary values: (V_0=00) and (V_1=01). For the latter, the leftmost black cell advances one position left at every step.

**Finite separation.** For every (0\le i<j) and any independently chosen times (r,s\ge0), some (0\le k<j) satisfies (V_i(r+k)\ne V_j(s+k)). In particular the words may start at different times on unrelated phases of the orbit.

For consecutive pair values (p,q), let (B(p,q)=(q_2\mathbin{\rm xor}(p_1\lor p_2),p_1)). Left inversion gives (V_{m-1}(t)=B(V_m(t),V_m(t+1))) for (m>0), and (B(00,00)=00). Therefore equality of two windows of length (j) implies equality of their predecessors on a window of length (j-1), replacing a zero spatial index by zero. If equality held for the indicated (i,j), after (j-1) repetitions it would identify (V_0) with (V_1) at one time. Their distinct permanent values give the contradiction.

**Cyclic consequence.** If a late prefix through offset (h) has a joint temporal period (P>0), its (h+2) pairs (V_0,\ldots,V_{h+1}) represent distinct cyclic rotations classes of (P)-letter words on four symbols. Equality up to a cyclic rotation would supply matching windows of arbitrary length by choosing the two starts on corresponding phases. Counting necklaces by the orbit-counting formula gives
\[
 h+2\le\frac1P\sum_{d\mid P}\varphi(d)\,4^{P/d}.
\]
For (P=2^m\ge2), this implies (h+2\le4^P/P+(1-1/P)4^{P/2}). This refines the labeled-pair count (h+2\le4^P) used in the W383 deficit proof. The backward temporal-pair map for bounding diagonal periods is due to Nersissian, *Diagonal Periods and Newton Supports of Rules 30, 86 and 135*, arXiv:2609.25077v1. The finite-window mismatch follows from the boundary phase above.

The two Lean modules state finite separation for the abstract and actual orbit; the cyclic counting corollary is a written deduction. Neither conclusion settles the frequency of black cells in the center column.
