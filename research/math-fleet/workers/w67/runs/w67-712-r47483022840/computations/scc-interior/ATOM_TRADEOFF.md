# Unequal atom floors and a source-only condition for mixed covers

Consider the notation of ATOM_FLOOR.md. Let \(r\ge1\) be an integer and \(0<\alpha\le3/4\). Assume every B atom has weight at least \(t/r\). In A it suffices that the **source endpoint** \(u\) of every selected AAB path \(u\to b\to v\) that belongs to any directed square has weight at least \(\alpha t\). Other A atoms can have arbitrary positive weights, even those serving as middle vertices of selected ABB faces. Set \(K=8\alpha,\ \gamma=K/2-K^2/12\). If
\[
 F(K,r)=K/2-K^2/36+
  {\gamma(1-K/6)\over r}
  +{K^2/144+\gamma(K-\gamma)/12\over r^2}\ \ge1,
\]
then \(t^3-(t-L)_+^3\le3D_t+8M\). One may interchange A and B.

Normalize \(t=1\), discarding zero-weight vertices; \(t=0\) is immediate. It is sufficient to handle \(B\ge1\). Indeed if \(B\le1\) at a strict violation, then \(M>0\) by the sharp empty-cover result. Scale the graph radially as in BLOCK_SPARSIFICATION.md. A violating scale that minimizes \(3D+8M\) on \(\lambda L\ge1\) exists in the interior. There \(2Z=3D+8M<1\), forcing both part masses to exceed one, using \(Z\ge L-AB\) and the small-part Jensen bound. The scale relative to the original graph is then greater than one, so the two assumed lower weight bounds are preserved. The same reasoning covers \(B=1\) if necessary.

Prescribe \(c_a=8\min(1,\alpha/U_a)\), with \(c_a=8\) for \(U_a=0\). For a selected AAB path the priced replacement through its sink \(v\) has total weight at most \(c_v U_v\,p_b p_v\le 8\alpha p_b p_v\le8p_u p_b p_v\). Only its source's lower bound has been used. Under \(0\le K\le6\) the proof of ATOM_FLOOR.md gives every A row a surplus \(\gamma s^2\), with \(s\) the flagged unit-prefix mass. This proof uses \(c_a\ge K\) when \(U_a\le1\), and \(c_aU_a=K\) when \(c_a<K\). Both assertions follow from the prescribed prices even if \(p_a<\alpha\).

The induced \(B\)-prefix partition has \(n\le r\) positive lengths. The exact expansion in ATOM_FLOOR.md has nonnegative mixed moment, second-moment coefficient \(\gamma(1-K/6)\), and cubic coefficient \(K^2/144+\gamma(K-\gamma)/12\). Dropping the mixed moment and using \(\sum\ell_i^2\ge1/n\ge1/r,\ \sum\ell_i^3\ge1/n^2\ge1/r^2\) proves the criterion directly.

| AAB source floor \(\alpha\) | B floor | Exact \(F(8\alpha,r)-1\) |
|---|---|---|
| \(1/4\) | \(1/4\) | \(11/1728\) |
| \(27/100\) | \(1/9\) | \(1557/1562500\) |
| \(11/40\) | \(1/12\) | \(491999/155520000\) |
| \(7/25\) | \(1/20\) | \(771521/263671875\) |
| \(9/32\) | \(1/28\) | \(2957/12845056\) |
| \(2/7\) | \(1/120\) | \(20291/14586075\) |

The sharper \(61/250\) calculation also needs this floor only on AAB sources, provided every B atom satisfies it. The exact value of the mixed moment and the length of the last B cell were retained there. AtomFloor.lean supplies formal source candidates for the row identity and its five small Bernstein charts. AtomTradeoff.lean gives the exact positive rational margins in this table.
