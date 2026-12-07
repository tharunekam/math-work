# Rare lengths on few parallel lines, with arbitrary exceptional points

For \(n\) sites on \(M\) occupied parallel lines, with populations \(w_i\), one has
\[
 R\ge \left({5\over8}+{1\over4}\sum_i(w_i/n)^2\right)n
          -O\bigl(n(M^4/n)^{1/7}\bigr).
\]
All constants are absolute. More generally, if \(n_0\) sites lie on these lines and \(k\le n_0\) other sites have arbitrary positions, their full set of \(n=n_0+k\) points has
\[
 R \ge \left({5\over8}+{1\over4}\sum_i(w_i/n_0)^2\right)n_0
       -O\bigl(n_0(M^4/n_0)^{1/7}+\sqrt{n_0k}\bigr).
\]
Here \(w_i\) count just the chosen \(n_0\) sites. In particular the arbitrary heavy-line argument in [the parallel-line paper](EXTREME_PINS.md) now gives \(R\ge(5/8-o(1))n\) whenever \(h\ge n^{43/52+\delta}\) points are collinear, for fixed \(\delta>0\). This uses the same published incidence estimate, with every other site unconstrained.

## Edges on other gaps

First work on the \(n_0\)-site configuration. Use the distinct selected gaps \(v_i\), source pin sets \(C_i\), target sets \(A_i\), and random spectra \(S_i\) from EXTREME_PINS.md. Put \(\alpha=M^4/n_0\). We may restrict to small \(\alpha\) and \(k/n_0\), as otherwise a sufficiently large error constant makes the assertion immediate. Use
\[
 \epsilon=\eta=\max\{\alpha^{1/7},\sqrt{k/n_0}\}<1/4.
\]
For a fixed selected index \(i\) let \(J_i\) count physical edges in the \(n_0\)-point set whose squared length appears in \(S_i\) but whose vertical gap differs from \(v_i\). We count these edges even if their length also belongs to another \(S_j\).

Consider two actual rows \(u,v\) of populations \(w_u,w_v\), allowing the same row for horizontal pairs. Let \(s\) be their nonnegative gap, and suppose \(s\ne v_i\). At pin \(a\in C_i\), an actual edge with abscissae \(b\) on row \(u\) and \(y\) on row \(v\) has its squared length in \(S_i(a)\) precisely when some \(x\in A_i\) satisfies
\[
  (x-a)^2-(y-b)^2=s^2-v_i^2 \ne0.
\]
The sought \(x\) is unique for each \(a,b,y\) because \(x\ge a\). Consider all points \((x,y)\) in the fixed target product and all pairs \((a,b)\) as curve parameters. For a positive right-hand constant, use the graph \(x=a+\sqrt{(y-b)^2+s^2-v_i^2}\). For a negative constant, use separately the two graphs \(y=b\pm\sqrt{(x-a)^2+v_i^2-s^2}\). Every family of a fixed sign consists of distinct translates of one graph with strictly monotone derivative. Apply the pseudoline estimate to each such family. In particular input points at coincident horizontal coordinates or on the same actual row cause no extra multiplicity of curve parameters. A horizontal row paired with itself can overcount an unordered edge, which only increases the upper bound. With \(C=|C_i|\ge\epsilon w_i/4\), averaging the resulting incidences over the \(C\) choices gives
\[
 O\bigl((w_iw_v)^{2/3}(Cw_u)^{2/3}/C+w_i w_v/C+w_u\bigr)
 \ \ll\ \epsilon^{-1/3}w_i^{1/3}(w_uw_v)^{2/3}
       +\epsilon^{-1}w_v+w_u .
\]
Summing over all \(i,u,v\) and applying Hölder separately to each exponent,
\[
 \mathbb E J\ \ll\ \epsilon^{-1/3}M^{4/3}n_0^{5/3}
                   +\epsilon^{-1}M^2n_0,\qquad J=\sum_i J_i .
\]
For our \(\epsilon\), this is \(O(n_0^2\eta^2)\). Indeed \(M^2/n_0\le\alpha\le\epsilon^7\). The previous proof also bounds the expected duplicate-label count \(\sum_{i<j}|S_i\cap S_j|\) by \(O(n_0\eta)\) with these parameters. There is a deterministic choice satisfying both estimates after enlarging both constants by a factor of three, by Markov's inequality. The selected union then contains \(n_0-O(n_0\eta)\) distinct positive labels. Assign each of them to one selected index that realizes it. Every counted label has now exactly one designated vertical gap. In the full ambient set, all of its supporting edges with a different gap, or involving any outsider, cost in total at most
\[
  J_* = J + kn \ll n_0^2\eta^2 .
\]
An outsider edge can be charged only once because its length has just one owner.

## Pairs available at the designated gap

Write \(p_y=w_y/n_0\) at each occurring height, and zero elsewhere. For \(v>0\) put \(T(v)=\sum_y\min(p_y,p_{y+v})\). At a fixed distance and fixed gap \(v\), every site on either row has at most two partners in the other, so there are at most \(2T(v)n_0\) contributing edges altogether. If \(T(v)\le1/2-\eta\), call the gap strongly safe. A frequent label owned by it, with at least \(n+1\) edges, uses at least \(2\eta n_0\) additionally charged edges. There are \(O(J_*/(\eta n_0))=O(\eta n_0)\) such frequent labels.

Suppose \(P\) owned frequent labels are horizontal. On a row of \(w\) sites in increasing order, at most \(\sum_{j=0}^{w-1}\min(P,j)\) rightward edges can have these lengths. Its deficit relative to \(wP\) is at least \(P\min(w,P)/2\). The selected horizontal palette has at most \(\max_i w_i\) entries, so \(\sum_i\min(w_i,P)\ge P\). Consequently these frequent labels require at least \(P^2/2\) additional edges; hence \(P\le\sqrt{2J_*}=O(\eta n_0)\).

For completeness, count physical edges at the remaining, unsafe gaps. Sort all \(n_0\) sites by increasing height with arbitrary order within ties. If \(d=\lceil(1/2+\eta)n_0\rceil\), then an unsafe gap \(v>0\) has both half-open interval masses strictly less than \(d\) sites, for any interval of vertical height \(v\). This follows by subtracting the distribution functions of \(p_y\) and its translate at the two endpoint conventions: the resulting differences are at most their total variation \(1-T(v)<1/2+\eta\). If one occupied height contains \(d\) sites, this already rules out every positive unsafe gap.

Otherwise all height blocks have size less than \(d\). A rank pair \(x+d<y\), with \(x,y\) zero based, joins different blocks. If its gap is unsafe and its two blocks are \([l_i,r_i)\), \([l_j,r_j)\), the interval inequalities say \(l_j-l_i<d\) and \(r_j-r_i<d\). It follows that \((x,y-d)\) and \((x+d,y)\) are two horizontal pairs. Each map is injective, and their ranges are disjoint: the first pair lies below rank \(d\), the second at or above \(d\). Writing \(H=\sum_i\binom{w_i}{2}\), there are at most \(H/2\) unsafe pairs with \(x+d<y\). Among all \(\binom{n_0-d}{2}\) such pairs, the others are strongly safe. Including the \(H\) horizontal pairs, at least
\[
 \binom{n_0-d}{2}+\tfrac12 H
 \ \ge\ (1/8+\tfrac14\sum_i(w_i/n_0)^2)n_0^2-O(\eta n_0^2+n_0)
\]
pairs are horizontal or strongly safe. This parameterized lower bound also holds if there are no unsafe gaps, simply by comparing it to \(\binom{n_0}{2}\).

Every other frequent selected label is owned by an unsafe positive gap. Its edges are available either from the complementary unsafe pairs or from \(J_*\). Distinct assigned labels cannot share an edge. Divide this total by \(n+1\ge n_0\), account for the \(O(\eta n_0)\) already bounded frequent selected labels and subtract from the \(n_0-O(\eta n_0)\) selected distinct lengths. This proves the stated coefficient and errors. If a single level contains at least \((1/2+\eta)n_0+1\) sites, there are no unsafe designated gaps and the same proof gives \(R\ge n_0-O(n_0\eta)\).

Finally, when \(h\ge n^{43/52+\delta}\) is an arbitrary collinear set, the localized equal-spoke calculation in EXTREME_PINS.md (for instance with \(t=n^{4/5}\)) gives \(k=o(n)\) exceptions outside \(M=O(n^{1/5})\) parallel lines provided \(D\le n\). For the rare-count conclusion, \(D>n\) alone only gives \(R>n/2\); instead, assume \(D\le 2n\). The same published upper bound \(Q_2\) and thin-group argument apply, because they only need \(D=O(n)\) and the constants are absolute at \(D\le 2n\). If \(D>2n\), \(R>3n/2\) already. Thus the \(5/8\) conclusion follows without restricting the ambient palette. The argument also retains the normalized square-population term on the chosen \(n-o(n)\) sites.

Independent checks of the foreign-edge incidence bound, disjoint ownership, error exponents, parallel-line theorem and heavy-line incidence transfer were completed by the W50 affine-direction worker. This probabilistic argument is conventional mathematics, and uses the standard pseudoline incidence theorem; the existing pure Lean rank and incidence modules do not alone certify it.
