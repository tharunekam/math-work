# Seven repeated-side vertices are necessary and sufficient for a uniform pure \(K=2\) counterexample

For a finite weighted bipartite tournament assume its selected square cover consists of ABB directed-path triples. Suppose B has \(m\le6\) vertices of equal weight \(w\) and every A weight is a positive integer multiple of \(w\). For every \(t\ge0\),
\[
t^3-(t-L)_+^3\le3D_t+2M.
\]
Already at \(m=7\) the inequality can fail with every vertex in both parts of precisely the same weight. This is the minimum repeated-side cardinality for failure on the globally uniform class. The integrality restriction matters: OneTypeSix.lean gives a six-B failure with nonintegral opposite weights.

For \(m=1\) or an empty cover there are no alternating squares, so the sharp pure theorem at \(M=0\) suffices. Normalize \(t=1\); for \(w\ge1\) any nonempty selected face already contributes at least \(2\). For \(m=2,\ldots,6\) and \(0<w\le1\), order B by nondecreasing outgoing A mass. With row \(E=\{i:b_i\to a\}\) let \(J(E)=\#\{i<j:i\in E,j\notin E\}\). The least expensive pure ABB cover costs \(\sum_a p_a w^2 J(E_a)\). Put \(\mu=3(1-mw)_+^2\); cases where \(\mu A<\mu\) have both part masses at most one and follow by Jensen.

The rational certificate provides \(q_i,y_i\ge0\) with
\[
 3(1-(m-|E|)w)_+^2+2w^2J(E)
 \ge\mu+w\sum_{i\in E}q_i,\qquad
 3(1-jw)_+^2+q_i j w\ge y_i\quad(j\in\mathbb N),
\]
and \(\mu+w\sum_i y_i\ge1\). Weight the first inequality by \(p_a\) and sum. Every B outgoing mass is an integer multiple \(jw\), so the second set of charges cancels the incidence term and proves the theorem. The five chart collections have 98 charts, 4,064 row budgets and 2,479 positive-integer B degree budgets. The least objective margin for \(m=6\) is \(25439/384000000\). Run `node verify_uniform_six.mjs` to recheck the signed-integer arithmetic and all real parameter values.

For \(m=7\), take seven B vertices and 37 A vertices, all of weight three. Give the A vertices labels \(0,\ldots,6\) with multiplicities \(4,5,5,5,6,6,6\). Each \(b_i\) points to every A vertex of label \(i\) and receives from every other A vertex. Select \(b_i\to a\to b_j\) when \(i<j\) and \(a\) has label \(i\). Every alternating square has two distinct B labels and the path through the smaller label is selected. At \(t=19\) the A outgoing masses are eighteen, and the B outgoing masses are three times the multiplicities. Hence
\[
 D_{19}=37\cdot3+3(7^2+3\cdot4^2+3\cdot1^2)=411,\qquad
 M=27(6\cdot4+5\cdot5+4\cdot5+3\cdot5+2\cdot6+6)=2754.
\]
Thus \(3D_{19}+2M=6741<6859=19^3\). The independent witness verifier checks all 585 alternating squares and 102 selected paths. UniformSeven.lean contains five definition-level kernel candidates. The upper bound is a native exact interval proof.
