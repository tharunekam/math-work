# Quantitative circular approximation at a vanishing six-landmark core phase

Consider the normal nine physical classes with masses \(t_i,t_i,U_i\), \(U_i=t_i+h,\ h=1/3-\sum t_i\). Edges between different local triples \((A_i,B_i,X_i)\), \((A_j,B_j,X_j)\) are allowed only on the three class pairs \(A_iB_j,B_iA_j,X_iX_j\). Interior and exterior adjacencies may otherwise be arbitrary subject to triangle-freeness. Suppose the physical minimum weighted degree is at least \(1/3-e\), with \(0<e\le1\).

**One-sided edit bound.** For each designated index \(i\), deleting unordered edge mass at most
\[
                          \xi=U_i+6e^{1/3}
\]
makes this entire graph homomorphic, respecting weights, to a finite ordered sequence of six-cycles. The standard model has three phase colors in each column, with two opposite-parity sites per color. Within a column different colors are joined precisely when their parities differ. From an earlier column only the next cyclic color in a later column is allowed. The result holds for weighted finite graphs and triangle-free graphons. The host has integrated weighted degree shortfall \(\int(1/3-\deg)_+\le e+2\xi\), and its half-energy infimum \(\beta\) is at least the original \(\beta-\xi\). These conclusions concern an explicit near-circular reduction; applying a quantitative sparse-half theorem for that resulting host is a separate step.

### A single tripartite block

Let the three independent classes of a block have masses \(w_0,w_1,w_2\). Assume the degree of each point of class \(j\) within the block is at least \(L_j-e\), with \(\sum L_j=\sum w_j\). The numbers \(L_j\) may differ. Fix offsets \(c_{j+1}-c_j=L_j-w_{j+2}\) in any chosen cyclic orientation; the sum condition makes them consistent. For \(x\) of class \(j\) put \(P(x)=c_j+\deg_{j+1}(x)\). If \(x\) is joined to \(y\) in the next class, their neighborhoods in the third class are disjoint, giving
\[
       P(x)-P(y)\ge-e,\qquad
       w_{j+2}-\mu(N_{j+2}(x)\cup N_{j+2}(y))
                              \le P(x)-P(y)+e .
\]

Choose potential bins of width \(\eta>0\) with a uniformly random offset modulo \(\eta\); order them by decreasing potential. A wrong-way edge can cross a bin boundary with probability at most \(e/\eta\). Within a common bin, every edge of two colors has endpoints missing at most \(\eta+e\) of the third color. Thus the unnormalized mass \(T\) of transversal bin triples satisfying odd edge parity is at most \((\eta+e)\) times the bin's unordered edge mass. Indeed an odd parity triple has exactly one edge by triangle-freeness, and is charged to that unique edge.

Write \(a,b,c\) for the three bin masses. If any color mass is below \(\theta>0\), delete all edges incident to the lightest color within the bin. This costs at most \(\theta(a+b+c)\) and leaves a bipartite column; the other two colors go on opposite sides. If all three masses are at least \(\theta\), independently sample anchors \(x_0,y_0,z_0\) in the three conditional distributions. Define bits
\[
 f_A(x)=W(x,z_0),\quad f_B(y)=W(y,z_0),\quad
 f_C(z)=W(y_0,z)\mathbin{\oplus}W(y_0,z_0).
\]
With \(\delta=T/(abc)\), the expected mismatch of a random \(AB\) dyad against \(f_A\oplus f_B\) is at most \(\delta\). The \(AC\) mismatch is the XOR of the two triple parities using \(y_0\) and \(z,z_0\), hence has expected probability at most \(2\delta\). The \(BC\) mismatch is the XOR of four such parities using \(x_0\) and the two choices \(y,y_0\), \(z,z_0\), giving at most \(4\delta\). Some anchors therefore give total edge deletion at most \((ab+2ac+4bc)\delta\le 7T/\theta\). After deleting only actual edges of matching endpoint bits, the original three color classes and the two bits embed that bin in a six-cycle.

For one or several disjoint blocks of total mass at most one, their aggregate unordered tripartite edge mass is at most \(1/3\). The sum of the three edit costs is at most
\[
       \frac{e}{3\eta}+\theta+\frac{7(\eta+e)}{3\theta}.
\]
One real choice of offsets and anchors attains those bounds in aggregate. Take \(\eta=e^{2/3}\), \(\theta=e^{1/3}\); the result is at most \(11e^{1/3}/3+7e^{2/3}/3\le6e^{1/3}\). The construction performs no regularity partition and has no dependence on the number of original vertices.

### Joining the two remaining local triples

Relabel the small core phase as \(X_0\). In each of the other two triples, the allowed external degrees give the local floors
\[
       L_A=L_B=t_i+h,\qquad L_X=t_i-h,\qquad
       L_A+L_B+L_X=2t_i+U_i .
\]
The two tripartite constructions apply simultaneously. Delete every edge incident to \(X_0\) at cost at most \(U_0\). Put the class \(A_0\) first as a singleton of color zero. Next place the ordered columns for the first local triple with \((A_1,B_1,X_1)\) labeled \((0,1,2)\). Insert \(B_0\) as a singleton of color one. Finally place the second ordered triple with \((A_2,B_2,X_2)\) labeled \((2,1,0)\). Its local tripartite potential uses this chosen color orientation. The three inter-triple links, the four links from the surviving outer singletons to the two other triples, and the possible \(A_0B_0\) edge all obey the earlier-to-later color increment \(+1\bmod3\). The now isolated \(X_0\) can be assigned to any site. Extra host edges only increase the upper estimate on the physical half cost. At \(U_0=0,e=0\) one can also take arbitrarily small \(\eta,\theta\) in the preceding lemma.

The [exact finite parity check](verify_rounded_tripartite_parity.py) enumerates the eight pair bits used in the four-anchor identity, checks all eight cross-interface types and the actual constants. The parity argument controls total deleted edge mass and does not require any pointwise bound on lost degree after deletion.
