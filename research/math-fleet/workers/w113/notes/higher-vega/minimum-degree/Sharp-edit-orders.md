# Optimal orders of missing and extra edges near a sharp half

Let \(q\) satisfy \(|q-1/2|\le1/12500\), let \(L(q)=(5q-2)/25\), and let \(e=L(q)-\beta_q(G)\). Use unordered edge masses and positive vertex weights summing to one. Suppose a triangle-free \(G\) satisfies either hypothesis of [the mean-shortfall local-density theorem](Mean-shortfall-local-density.md): its mean degree shortfall at one third is sufficiently small, or deleting edge mass at most \(10^{-6}\) makes it five-cycle-mappable. For \(0\le e\le1/4000000\), choose a five-colouring minimizing the mass \(F\) of incompatible edges. Write \(M\) for the compatible edge mass missing in this partition. Then
\[
            F\le3500e^{3/2},\qquad
            M\le \frac{e}{q-2/5}+O(e^{3/2}) .
\]
The implicit absolute constant can be chosen uniformly on the whole indicated \(q\)-interval. In particular the least one-sided deletion cost is of order at most \(e^{3/2}\). The exponent \(3/2\) is best possible; the first-order missing-mass coefficient \(1/(q-2/5)\) is also best possible. The class-size errors in the minimizing partition are \(O(e)\). At \(q=1/2\) the sharp limiting missing-mass coefficient is ten.

## Working in a colouring that actually minimizes deletions

The previous theorem provides some physical colouring with \(F\le(1200/199)e\). The minimizing colouring has at most that many outside edges. Every vertex in it individually minimizes its outside degree over the five possible choices, because recolouring a single vertex changes the outside edge mass by its weight times the change in its outside-neighbour degree. In particular, if \(z_i\) are the masses of a vertex's neighbours of the five colours, its outside degree is the minimum weight outside an independent pair of this pentagon.

We justify the preliminary bounds for this *particular* minimizing colouring. The transport estimates in the previous theorem show that \(\beta_{1/2}(G)\ge1/50-99/10000000\). Removing all outside edges gives a five-cycle-mappable graph of half minimum at least \(1/50-99/10000000-(1200/199)e\). Its ten-half bounds show that all five class sizes lie in \([199/1000,201/1000]\). The ten \(q\)-selectors in this partition have average at most \(L(q)-(12/125)M+(23/50)F\). Therefore
\[
            M\le(125/12)\,[1+(23/50)(1200/199)]e <40e
\]
when \(e>0\), and \(M=0\) at zero. The same two-orientation comparison used in the previous theorem gives \(\max_i|w_i-1/5|\le425e\).

For each vertex, triangle-freeness gives \(\sum z_i z_{i+1}\le M\), since the product on each compatible pair is absent in the actual graph. Apply [the sharp pentagon cover inequality](Mean-shortfall-local-density.md): its outside degree is at most \(3\sqrt{M/5}\). Thus the common-neighbour charging argument, now applied with this improving degree bound, gives
\[
       F\le\frac{6000}{199\sqrt5}M^{3/2}
            \le\frac{6000\cdot40^{3/2}}{199\sqrt5}e^{3/2}
            <3500e^{3/2}.
\]
Every selector fraction in the ten-policy average is \(\lambda_{ij}=(q-w_i-w_k)/w_j=5q-2+O(e)\), uniformly in \(i,j,q\). Each missing compatible edge therefore receives coefficient \((\lambda_{ij}+\lambda_{ji})/10=q-2/5+O(e)\). Keeping the nonpositive spectral term discarded, and bounding the total extra-edge contribution by \(F\), gives \(e\ge(q-2/5-O(e))M-F\). The uniform lower bound \(q-2/5\ge1/10-1/12500>0\), the preliminary \(M\le40e\), and the new bound on \(F\) prove the asserted expansion.

## A sharp obstruction to deleting fewer extra edges

Choose small rational \(s>0\), let \(t=s^2\), and start with five classes of equal mass \(w=(1-t)/5\) forming a complete cycle. In each of two consecutive classes 0 and 1 distinguish a site \(S_0,S_1\) of mass \(s\). Delete their mutual edges, of mass \(s^2\). Add a new independent site \(Z\) of mass \(t\) whose entire neighbourhood is \(S_0\cup S_1\). The construction is triangle-free. It is an eight-site rational weighted graph, and common-denominator blow-ups give ordinary graphs.

Its exact least edge mass to delete into any five-cycle-mappable graph is \(ts=s^3\). To see that no zero deletion suffices, choose a transversal five-cycle from the five large remaining sites. Its homomorphism to the five-cycle is an automorphism. Each \(S_i\) is fixed by its two pinned neighbour labels, which force label \(i\). Their two labels are adjacent and admit no common neighbour, so there is no possible label for \(Z\). Deleting its edges to just one \(S_i\) is sufficient. All eight-site edges have mass at least \(ts\) for small \(s\). Passing to a blow-up or a fractional partition cannot improve the optimum below the best integral colouring of these eight types: independently choose one uniform representative colour in each independent type. Edge costs are preserved in expectation because every occupied rectangle is complete.

Only \(Z\) can be below one third in degree when \(s\) is small, so \(D=t(1/3-2s)\to0\). Every mass-\(q\) selector uses at least \(q-t\) of the original balanced base. The undeleted base contributes at least \((1-t)^2 L((q-t)/(1-t))\), and the distinguished missing pair can cost at most \(s^2\). Consequently
\[
       0\le e\le s^2+(5q+1)t/25-3t^2/25=O(s^2).
\]
The local theorem applies since deleting \(ts\) edges in mass makes the graph five-cycle-mappable. Since \(F=s^3\), the bound already proved also gives \(e=\Omega(s^2)\). Thus \(F=\Theta(e^{3/2})\). In this example the exceptional site has degree \(2s\), illustrating the range genuinely permitted by an integrated rather than pointwise shortfall.

## Sharpness of the coefficient for missing edges

Take a balanced complete five-cycle graphon and keep weight \(1-p\) on each allowed rectangle. Its mean degree is \((2/5)(1-p)\), every row has that degree and \(D=0\) for small \(p\). Its entire \(q\)-profile is the old profile multiplied by \(1-p\). In the cycle colouring \(F=0,\ M=p/5,\ e=pL(q)\). Their exact ratio is \(1/(q-2/5)\).

Here is a finite simple realization to arbitrary relative precision. For any rational \(p\to0\) take five equal sufficiently large parts, put independent edges of probability \(1-p\) on the compatible pairs, and zero elsewhere. Such graphs converge in cut distance to the displayed step graphon as the part size tends to infinity (equivalently apply concentration to each of the finitely many types and union-bound over vertex subsets). Choose the order so the cut error and reciprocal part size are \(o(p)\). In each part distinguish one vertex and fill all its edges to both neighbouring parts. This changes \(O(n)\) edges and preserves triangle-freeness. The five distinguished vertices induce a pentagon, and every other vertex has the two designated neighbours forcing its class in every homomorphism. The minimizing partition therefore has \(F=0\) and the same \(M=p/5+o(p)\) up to a cycle automorphism. The cut Lipschitz estimate at mass \(q\) gives \(e=pL(q)+o(p)\). If desired, concentration of the finite row degrees also permits minimum degree greater than \(n/3\). Thus the coefficient is sharp even on actual finite five-cycle blow-ups with missing edges in the closed-degree regime.

[Exact eight-site and tangent replay](verify_sharp_edits.mjs) · [Arithmetic output](sharp-edit-replay.json) · [Full first-order polytope](First-order-local-profiles.md).
