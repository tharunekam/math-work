# Positive edge density forces a one-edge or adjacent-two square

Let \(H\subseteq Q_n\) be square-free, \(p=|E(H)|/(n2^{n-1})\), and \(\delta\) the proportion of geometric squares containing exactly one edge or exactly two adjacent edges. If \(\delta=0\), then the mean degree is at most \((2+o(1))n^{2/3}\). For arbitrary square-free graphs, any positive limiting edge density forces a positive limiting \(\delta\). The quantitative inequality below scales as \(p^9\) for small fixed \(p\).

Write \(R(x)\) for the retained directions at a vertex \(x\) and \(M(x)\) for the missing ones. On the set of directions define \(L_x\) by joining \(i,j\) when both of the sides of their square incident at \(x+e_i+e_j\) are retained. At least one of the two root sides is missing since a full square is forbidden. If \(\delta=0\), exactly one is missing: two missing root sides and two present far sides would be an adjacent-two square. Keep just the \(R(x),M(x)\) cross edges of \(L_x\) to define \(J_x\) in the arbitrary case.

## The forbidden oriented \(3\)-by-\(2\) configuration

Assume every square has type empty, parallel-two or three. Missing-edge components are coordinate subcubes. Indeed if the \(i,j\) edges at a root are both missing, both far sides are also missing. Missing direction sets therefore agree at the ends of each missing edge, and following all such directions gives the entire subcube. Distinct cells of this partition have at least one opposing fixed literal and never exactly two. If two cells had precisely two, choose vertices agreeing on all other coordinates and both in the respective cells. All four sides of the resulting square cross between cells, a contradiction.

There cannot be three directions in \(R(x)\) and two in \(M(x)\) with all six cross pairs in \(J_x\). It suffices to restrict and translate to the five-cube spanned by these directions, with \(x=0\). Denote the three retained labels by \(i,k,l\) and the missing labels by \(b,c\). Denote the cell at \(\{i\}\) by \(A_i\) and the cell at \(\{i,b\}\) by \(B_{ib}\), with parallel notation for all labels. The cell at the origin contains both \(\{b\}\) and \(\{c\}\). The six cross tests imply:

* \(A_i\) fixes \(i=1,b=c=0\). Each \(B_{ib}\) fixes \(i=b=1\), because both incident edges pointing towards \(\{b\}\) and \(\{i\}\) are retained.
* For \(i\ne k\), the distinct cells \(A_i,A_k\) have exactly one opposing literal, either \(i\) or \(k\). Thus exactly one of \(A_i\) fixing \(k\) and \(A_k\) fixing \(i\) is true.
* \(A_i\) and \(B_{kb}\) oppose on \(b\); their only other potential oppositions are \(k\) if \(A_i\) fixes \(k\), and \(i\) if \(B_{kb}\) fixes \(i\). Exactly two oppositions are forbidden. Therefore \(B_{kb}\) fixes \(i\) precisely when \(A_i\) fixes \(k\). The same statement holds for \(c\).

For each retained \(i\), let \(z_i\) record whether \(B_{ib}\) fixes \(c\). The distinct cells \(B_{ib},B_{ic}\) oppose exactly once on their two possible coordinates \(b,c\), so \(B_{ic}\) fixes \(b\) precisely when \(z_i=0\). Now \(B_{ib},B_{kc}\) have exactly one opposing literal among \(i,k\) by the preceding bullets. Their total separation is \(1+z_i+(1-z_k)\). It cannot be two, hence \(z_i\ne z_k\) for every pair of distinct retained labels. Three pairwise different binary values do not exist. This proves the local assertion. In particular the rooted far graph is free of \(K_{3,3}\). Orientation matters: two retained and three missing directions with all six cross tests can occur.

## Mean degree for the exact class

At any root, put \(r=|R|,\,m=n-r,\,e=|J_x|\) and write \(d_i\) for the degree of \(i\in R\) in \(J_x\). Each pair of missing directions has at most two common retained neighbors. Thus
\[
      \sum_{i\in R}\binom{d_i}{2}\le 2\binom m2,\qquad
      e^2\le r\{e+2m(m-1)\}.
\]
In particular \(e\le r+\sqrt{2r}\,m\), also valid when \(r=0\). Every pair of incident retained edges is a pair of far sides for exactly one opposite root. Consequently \(\mathbb E_x e=\mathbb E_x\binom r2\). If \(D=\mathbb E r\), Jensen's inequality, including concavity of \((n-r)\sqrt r\), gives
\[
       D^2\le 3D+2\sqrt2\,(n-D)\sqrt D .
\]
In particular \(D\le(2+o(1))n^{2/3}\). This is an upper bound; the optimal growth rate within this class remains open.

## Quantitative forcing in any square-free graph

Write \(a\le\delta\) for the fraction of adjacent-two faces. Set \(s_x=|R(x)|/n\) and \(t_x=|J_x|/n^2\), the probability for an ordered uniform pair to be an edge oriented from \(R\) to \(M\). A far pair with both root sides absent comes from precisely one of the four root choices on an adjacent-two square. Therefore
\[
 \mathbb E t_x
    ={\mathbb E\,r(r-1)\over 2n^2}-{n-1\over8n}a
    \ \ge\ {p^2-p/n\over2}-{n-1\over8n}a .
\]
Draw three retained-side labels and two missing-side labels independently from all \(n\) coordinates, requiring their indicated sides and all six edges. At fixed \(x\) the probability is at least \(t_x^6/[s_x^3(1-s_x)^4]\), interpreted as zero at a trivial shore. Indeed, after normalizing both shores, averaging the cube of the common-neighbor fraction of two missing-side labels and then applying Jensen again to degrees gives at least the sixth power of the edge density. Multiply by \(s_x^3(1-s_x)^2\) to undo the shore conditioning. Hölder and concavity of \(s^{3/5}(1-s)^{4/5}\) now give a global lower bound
\[
       {(\mathbb E t_x)^6\over p^3(1-p)^4}.
\]
There are only four possible within-shore label collisions, of total probability at most \(4/n\); coincidences between shores never meet the requirements. With distinct labels, the forbidden configuration proves that its five-face must contain a one-edge or adjacent-two square. A random five-face contains an expected \(80\delta\) such squares. Given its unordered axis set and the root, at most one of the ten choices of which three labels are on the retained side can succeed. This improves the resulting union bound to \(8\delta\). For \(0<p<1\) and \(n\ge5\) this proves
\[
 \frac{\bigl[(p^2-p/n)/2-(n-1)a/(8n)\bigr]_+^6}
      {p^3(1-p)^4}
     \ \le\ 8\delta+4/n.                                     \tag{1}
\]
For example, at a fixed limiting density \(p>0\), either the limiting adjacent-two fraction already exceeds \(2p^2\), or (1) gives \(\liminf\delta\ge p^9/[32768(1-p)^4]\) along a subsequence attaining the lower limit. The elementary counting proof and its finite checks are independent of the earlier \(0.570429\) finite-dimension bound in missing_edge_subcube_partitions.md.

## Arbitrary directional weights and a missing-edge variation identity

Let \(\pi_i\) be nonnegative axis weights of sum one and \(\alpha=\max_i\pi_i\). Sample ordered axes independently with these weights, counting colliding pairs as zero in every square statistic. Write \(p_\pi=\mathbb E_x\sum_i\pi_i f_i(x)\), and use \(a_\pi,\delta_\pi\) for these unnormalized adjacent-two and combined frequencies. Since the five draws in the proof of (1) are exchangeable, the same proof gives
\[
 \frac{[(p_\pi^2-\alpha p_\pi)/2-a_\pi/8]_+^6}
 {p_\pi^3(1-p_\pi)^4}
 \ \le\ 8\delta_\pi+4\alpha .
\]
For the union bound, sample all five axes with replacement. On distinct labels each of the 80 squares in their five-face is indexed by a pair and a subset of the other three labels. The unconditional root is still uniform after those flips. Exchangeability gives the same factor \(1/10\), and same-shore collisions cost at most \(4\alpha\).

In the exact class this has a stronger finite rate from the two-neighbor bound. Put \(r=\pi(R), m=1-r\), \(u_i=\sum_{j\in M}\pi_j1[ij\in J_x]\), and \(t=\sum_{i\in R}\pi_i u_i\). Each distinct missing pair contributes at most \(2\alpha\) total common-neighbor mass; repeated labels contribute at most \(\alpha t\). Hence
\[
       t^2\le r\sum_{i\in R}\pi_i u_i^2
            \le \alpha r(2m^2+t).
\]
The weighted far-side charge gives \(2\mathbb E t\ge p_\pi^2-\alpha p_\pi\). The same quadratic estimate and Jensen argument prove
\[
      p_\pi^2\le 3\alpha p_\pi+
             2\sqrt{2\alpha}\,(1-p_\pi)\sqrt{p_\pi}.
\]
In particular \(p_\pi\le(2+o(1))\alpha^{1/3}\) when \(\alpha\to0\).

There is also a direct interpretation for arbitrary square-free graphs. With independent \(\pi\)-axes \(i,j\) and uniform \(x\), the chance that the \(i\)-edge is missing and \(f_j(x)\ne f_j(x+e_i)\) equals \(\delta_\pi/2\). For a one-edge or adjacent-two face exactly one half of the ordered rooted tests have this property. Empty, parallel-two and three-edge faces contribute zero. Thus at any fixed positive density and diffuse weights, walking across a missing edge changes a positive fraction of the other direction indicators, on average.

