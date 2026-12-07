# Second moments of the Pasch marks

Continue in the [all-cyclic case](pasch-line-variance.md). In one exterior plane \(S\) with root \(z\), fix a point \(p\in S\). Among the six lines of \(S\) on \(p\), let \(k_p\) be the number marked at \(p\), \(o_p\) the number marked at a different point, and leave the others unmarked. Define plane statistics
\[
 A=\sum_{p\in S}\binom{k_p}{2},\qquad
 C=\sum_{p\in S}k_po_p,\qquad
 E=\sum_{p\in S}\binom{o_p}{2}.
\]
For uniform \((S,z)\), set \(H={\mathbb E}h\), where \(h\) counts marked lines of high local Pasch degree in \(S\). Then the exact three pair marginals are
\[
 {\mathbb E}A=2H-39/5,\quad {\mathbb E}C=312/5-4H,\quad
 {\mathbb E}E=78/5+2H .
\]

## The thirteen groups at a physical point pair

Fix distinct physical points \(p,z\), with common line \(x\). The thirteen planes on \(x\) partition the 65 other physical lines through \(p\) into thirteen groups of five. The local cyclic table gives the multiplicities (mark at \(p\), mark elsewhere, unmarked) as \((2,1,2)\) in a group where \(x\) has local Pasch degree one, and \((0,3,2)\) where it has degree three. Determine these multiplicities directly by taking, for each candidate line \(L=\{p_0,p_1,p_2\}\), the Steiner products of the two \(z\)-reflections for each candidate fixed endpoint. All 156 ordered choices of a physical local line and its ordered pair are checked in the [source](pasch-mark-pair-marginals.cjs).

Let \(g=13-t_x\) count groups of the first type. Every pair of directions from different groups determines exactly one plane \(S\) on \(p\) missing \(z\), and within-group pairs determine none. The contributions to \(A,C,E\) at \(p,z\) are thus
\[
 2g(g-1),\qquad 76g-4g^2,\qquad \binom{39-2g}{2}-3(13-g).
\]
There are six ordered \(p,z\) on each physical line. The total number of \((S,z)\) is \(60\ell\) for \(\ell=2926\) physical lines. Both \(g\) and \(t_x\) have mean \(13/2\) and the same second moment. Divide the three preceding formulas by ten after averaging over lines, then substitute \(H=(65+2{\mathbb E}t_x^2)/20\).

## Six checked assignments suffice at each endpoint

Each row of the [certificate](pasch-mark-pair-marginals.json) gives 26 marks on one cyclic plane. Every one of its thirteen Pasches satisfies the no-three rule and has exactly one complete signing. The checker independently recomputes the five statistics \((r,h,A,C,E)\) from each row. The three laws below are exact convex combinations; all displayed weights are integer numerators in the certificate's row order.

| \(H\) | Weights | Denominator |
|---:|---|---:|
| \(15/2\) | \(1,3,1,3,1,1\) | 10 |
| \(39/5\) | \(1,2,1,3,1,2\) | 10 |
| \(33/4\) | \(2,1,8,4,2,3\) | 20 |

Each law has \({\mathbb E}r=78/5\) and all three required pair marginals. At \(H=39/5\), the five means are \((78,39,39,156,156)/5\). Interpolation verifies feasibility of these exact first- and second-order conditions for every rational \(15/2\le H\le33/4\), or \(42.5\le{\mathbb E}t_x^2\le50\). The assignments encode the coupled marks of one exterior plane. The interpolation supplies no choice of the full 1,463 planes, and the endpoint \(33/4\) is an explicitly achieved value rather than a proved optimum.
