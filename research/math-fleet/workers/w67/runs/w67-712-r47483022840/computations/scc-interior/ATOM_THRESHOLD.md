# Mixed square covers with a lower bound on one part's atom weights

Let \(A,B\) be the parts of a finite weighted bipartite tournament. Let \(U_v\) denote outgoing mass, \(L\) total mass, \(D_t=\sum p_v(t-U_v)_+^2\), and \(M\) the weight of any family of directed-path triples meeting every alternating directed square. Faces of both types may be present. Write \(k=9-3\sqrt5\).

For any \(P\ge k\) and \(t\ge0\), if every positive atom of one part has weight at least \(kt/P\), then
\[
t^3-(t-L)_+^3\le3D_t+P M .
\]
The other part has arbitrary cardinality and weights. In particular \(P=8\) needs minimum weight \(kt/8\), and \(P=6\) needs \(kt/6\). An orientation with empty selected family has a pure cover and needs no lower bound on its atom weights.

Remove zero weights, swap parts if needed, and scale to \(t=1\). The cases of an empty part and \(t=0\) follow directly. Put \(s_0=\min_{a\in A}p_a\), so \(P s_0\ge k\). Price any ABB face incident with \(a\) at \(c_a\) times its original weight, where \(c_a=P\min(1,s_0/U_a)\) for \(U_a>0\), and \(c_a=P\) for \(U_a=0\).

Keep the initially selected ABB faces. Each initially selected AAB path \(u\to b\to v\) has completing \(d\in B\) only if \(v\to d\to u\). For each \(d\), add the ABB face through \(v\). Their combined priced cost divided by the AAB face weight is
\[
 (c_v/p_u)\sum_{d}p_d\le (c_v/p_u)U_v\le P s_0/p_u\le P .
\]
This explicit choice of the *sink* \(v\) works throughout; it avoids any appeal to a maximum of row degrees. Thus a pure ABB cover of priced cost at most \(PM\) exists.

Order \(B\) by nondecreasing outgoing mass measured with \(p_ac_a\) on \(A\). Give the resulting vertices adjacent intervals of their original lengths \(p_b\) in \([0,B]\). In row \(a\) flag positions with \(b\to a\), and let \(J_a\) be their inversion area (a flagged position followed by an unflagged one). In the chosen order the full smaller middle class of each B pair gives its least expensive pure cover, so \(\sum_a p_a c_a J_a\le PM\). Sorting by the priced mass need not sort the original outgoing masses.

Take \(S=\min(B,1)\). We claim, for every row, that
\[
 3(1-U_a)_+^2+c_aJ_a\ \ge\
 3(1-S)^2+k\int_{[0,S]\ {\rm flagged}} (1-u)\,du .
\tag{1}
\]
For \(c_a\ge k\) this is the prefix inequality of SHARP_ONE_TYPE_BLOCK.md. That proof uses only the row's flagged and unflagged positions, so it applies in the priced order. If \(c_a<k\), then \(c_a=P s_0/U_a\), \(U_a>1\), and \(S=1\). Write \(s\) for flagged mass in the unit prefix and \(j\le s(1-s)\) for its inversion area. The unflagged mass outside is \(U_a-1+s\), and the integral is \(j+s^2/2\). The left side in (1) is at least \(c_a[j+s(U_a-1+s)]\). Subtract \(k(j+s^2/2)\); its coefficient of \(j\) is negative, so its minimum occurs at the upper bound \(s(1-s)\). There the difference is \(s(c_a U_a-k)+ks^2/2\ge0\).

Weight (1) by \(p_a\) and add the B deficits on the same prefix. With \(V(u)\) the original outgoing mass of \(b\) at \(u\), the integrand is at least \(z-z^2/12\) for \(z=k(1-u)\), since \(3(1-V)_+^2+zV\ge z-z^2/12\). For \(B\ge1\) the resulting bound is \(k/2-k^2/36=1\). For \(B<1\le A\) the omitted integral is at most \(k(1-B)^2/2\), absorbed by \(3A(1-B)^2\). For \(A,B\le1\), including \(L\le1\), use the elementary two-mass Jensen calculation in SHARP_ONE_TYPE_BLOCK.md. This proves the theorem.

The accompanying arithmetic module formalizes the sink-face price budget and the deficient-price row inequality. The complete graph statement above also uses the finite ordering and existing one-type integral argument.
