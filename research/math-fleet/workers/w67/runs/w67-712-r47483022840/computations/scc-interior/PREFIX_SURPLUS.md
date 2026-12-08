# Using the unused squared prefix residual at arbitrary support

Let both part masses of a finite weighted bipartite tournament be at least one, at normalized threshold one. Use an arbitrary selected directed-path cover of the alternating squares. Write A,B for the part masses, \(r_i=(1-U_i)_+\), \(Z_A=\sum_{i\in A}p_i r_i\), \(Z_B=\sum_{j\in B}q_j r_j\), \(Z=Z_A+Z_B\). The source notation and first-unit clipping construction are as in VARIANCE_DUAL.md. The following bound works at any finite cardinality.

For any unit prefix of B in any order and any A row i, write \(s_i\) for its incoming mass in that prefix, \(I_i\) for the corresponding flagged first moment and \(J_i\) for its total inversion area. Let \(c_i=1/\max(1,U_i)\). The pointwise proof there actually establishes
\[
 \tfrac12r_i^2+c_iJ_i\ \ge I_i+\tfrac12(s_i-r_i)^2.                 \tag{1}
\]
If \(U_i\le1\), the area bound is \(J_i\ge I_i+s_i^2/2-s_i r_i\). If \(U_i\ge1\), then \(r_i=0\); the bound there uses \(I_i\le s_i-s_i^2/2\) and gives \(c_iJ_i-I_i\ge s_i^2/2\). In both cases
\[
 0\le s_i-r_i\le h_i:=\min(1,B-1,U_i,B-U_i).
\]
Indeed \(s_i\ge1-U_i\), while \(s_i\le\min(1,B-U_i)\), and the resulting upper bound equals the four-way minimum by splitting U and B−U at one.

The full outgoing A mass encountered in the unit B prefix is \(\sum_i p_i s_i\). At a B atom with outgoing mass V one has \(V\ge 1-(1-V)_+\). Hence even on a partial last B atom, \(\sum_i p_i s_i\ge1-Z_B\), so \(\sum_i p_i(s_i-r_i)\ge1-Z\). This holds in every B order, including an order optimized after deleting A sources. For a nonnegative parameter \(\lambda\), let R denote retained A vertices and D denote deleted A sources. Applying \(x^2/2\ge\lambda x-\lambda^2/2\) to (1) gives the lower surplus
\[
 \sum_{i\in R}\tfrac12p_i(s_i-r_i)^2
 \ge\lambda(1-Z)-A\lambda^2/2-
       \sum_{i\in D}p_i(\lambda h_i-\lambda^2/2).                   \tag{2}
\]
Combine this with RETAINED_SOURCE_VARIANCE.md. Its effective deletion cost \(p_i\theta_i\) may now be replaced by \(p_i[\theta_i+(\lambda h_i-\lambda^2/2)_+]\) while obtaining the universal right hand bonus \(\lambda(1-Z)-A\lambda^2/2\). Retention still costs \(m_i\). Selecting the cheaper option independently for every source is valid because (1) and (2) hold for every B order and retained subset.

After multiplying this inequality by a, and its part reversal by b, the previous score gains for every \(\lambda\ge0\)
\[
 a\lambda(1-Z)-aA\lambda^2/2-
    (\lambda\min(1,B-1)-\lambda^2/2)_+ S_A,\qquad
 S_A=\sum_{i\in\mathcal S_A}p_i(a-(8-b)p_i)_+.                     \tag{3}
\]
Add the independent B contribution with its own parameter. Indeed increasing a nonnegative deletion multiplier t in \(a\min(m,pt)-cpm\le pt(a-cp)_+\) changes this upper bound by at most the stated cost. Bounds obtained by summing over all A vertices remain valid. The same derivation allows any valid total face price in place of eight.

Dropping the favorable quadratic correction in the penalty increment gives the simpler optimized nonnegative gain
\[
 \frac{[a(1-Z)-\min(1,B-1)S_A]_+^2}{2aA},
\]
plus its part reversal. A stationary strict violation has \(Z<1/2\). For exact interval bounds one may consequently use 1/2 in place of \(1-Z\), an upper bound on A in the denominator, and upper bounds on B and \(S_A\) inside the positive part. This argument does not require a bound on maximum outgoing mass, the number of weights, or the number of sources. It improves the price certificate but does not on its own establish the unrestricted block conjecture.

Run node verify_prefix_surplus.mjs. Its integer diagnostic computes the actual inversion area and verifies both (1) and (2) for full orientation tables and arbitrary retained subsets at bounded orders. (3) follows from the displayed inequalities for arbitrary real weights.
