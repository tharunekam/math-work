# Sharp translate expansion and complete finite pattern statistics of quadratic residue supports

Let \(A_i\) be ordinary integer \(B_3\) rows of \(n_i\to\infty\) sites, diameter \(X_i\asymp n_i^3\), and \(M_i\asymp n_i^2\). Write \(R_i=A_i\bmod M_i\), \(N_i=|R_i|\asymp n_i\). For any nonempty fixed finite \(B\subset\mathbb Z\), put \(k=|B|\), \(m_B(r)=|\{b\in B:b+r\in B\}|\), and \(m(B)=\max_{r>0}m_B(r)\), taking zero for a singleton. Then
\[
       |R_i+B|\ \ge\ (k-m(B)/2)\,N_i-o(n_i).
\]
For every such \(B\), the leading coefficient is attained exactly by critical rows of arbitrarily large size. Thus a fixed Sidon pattern of \(k\ge2\) translates expands by at least \(k-1/2\), and a \(k\)-term progression expands by at least \((k+1)/2\).

Indeed let \(C_i(r)=|\{y\in R_i:y+r\in R_i\}|\). The affine triangle estimate in *AffineResidueTriangleProfiles.md* shows that all triple intersections of the translates of \(R_i\) by distinct elements of \(B\) are \(o(n_i)\). Since \(B\) is fixed, inclusion and exclusion yields
\[
       |R_i+B|=kN_i-\sum_{r>0}m_B(r)C_i(r)+o(n_i).
\]
The union of edges in the finitely many positive directions in \(B-B\) is a matching after \(o(n_i)\) edge deletions, so the sum of these \(C_i(r)\) is at most \(N_i/2+o(n_i)\). This proves the lower bound.

For exact attainment choose a positive maximizing direction \(r\) and use the two-sheet construction of *AffineResidueTriangleProfiles.md* with every original quartic fibre assigned direction \(r\). The new residue support is a union of pairs \(\{Tz,Tz+r\}\) modulo \(TM\), for distinct \(z\bmod M\); take \(T>3r+\max B-\min B\). After a common translation of \(B\), \(B\cup(r+B)\) occupies offsets in \([0,T)\). Consequently the expansions from different \(z\)'s are disjoint. Each has \(2k-m(B)\) members, giving exact equality. For a singleton every row gives equality.

## Joint classification of any finite collection of local tests

More generally fix a finite \(B\subset\mathbb Z\) and a real function \(\Psi\) on subsets of \(B\), with \(\Psi(\varnothing)=0\). At a residue \(t\) let \(L_i(t)=\{b\in B:t+b\in R_i\}\). Along a convergent subsequence put \(c_r=\lim C_i(r)/N_i\) for the finitely many positive differences within \(B\). Then
\[
 \lim_i\frac1{N_i}\sum_{t\bmod M_i}\Psi(L_i(t))
 =
 \sum_{b\in B}\Psi(\{b\})
 +\sum_{\substack{a,b\in B\\a<b}}
 \big(\Psi(\{a,b\})-\Psi(\{a\})-\Psi(\{b\})\big)c_{b-a}.
\]
The contribution of locations with at least three hits is \(o(n_i)\); this holds for any bounded test because there are only finitely many triples to sum. The identity is exact at locations with one or two hits after expanding into singleton and pair contributions. Conversely every nonnegative finite vector of \(c_r\)'s with sum at most \(1/2\) is realized by actual cubic-diameter \(B_3\) rows with all vertices distinct modulo their quadratic moduli, as proved in the affine construction. Combining the supports of any finite list of tests gives the complete joint limiting region as the affine image of this simplex. In particular the vector of expansions by fixed \(B_j\)'s has exactly the attainable coordinates \(|B_j|-\sum_r m_{B_j}(r)c_r\) for one common such vector.

All profiles here concern the support of the vertices modulo \(M_i\); the definition uses cardinality of the distinct residues for normalization. The proof uses no density hypothesis on an infinite \(B_3\) row.
