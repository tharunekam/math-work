# Empty faces and even-square defects of a possible 683-edge graph

Every square-free \(683\)-edge graph on \(Q_8\) has an empty square and at least **17 squares with even occupancy**. Its even squares cannot all contain one vertex. The numerical optimum \(682\) for the smaller class in which every square has odd occupancy is due to Minamoto. The unrestricted published upper bound is \(683\). [Zhou et al., §1](https://arxiv.org/html/2611.27284v2).

## An exact degree certificate for emptiness

For a square-free graph on \(Q_8\), let \(N_0\) count empty squares and \(N_{\parallel}\) count two-edge squares whose retained edges are opposite. Give present edges sign \(+1\) and missing edges sign \(-1\). If \(d_v\) is the degree at \(v\), expanding the square of the signed degree gives
\[
 \sum_v(2d_v-8)^2=2048+8(N_0-N_{\parallel}).
\]
Each vertex contributes eight diagonal terms. Each pair of incident edges lies at one corner of one square, with coefficient two. On a square with an odd number of retained sides the four corner products sum to zero. They also sum to zero for two adjacent sides. The corner sums on empty and parallel-two squares are \(4,-4\), respectively. Using \(\sum_vd_v=1366\) now gives
\[
 N_0=N_{\parallel}+1+
        \frac12\sum_v(d_v-5)(d_v-6)\ \ge\ N_{\parallel}+1.
\]
Each summand is nonnegative at integer degree.

In an odd-square graph the two corner products on either parity already cancel within each square. Thus the signed square sum per parity is exactly \(1024\), and an odd-square graph with \(m\) edges satisfies on **each** parity
\[
 H=\sum_{v\text{ of that parity}}(d_v-5)(d_v-6)=2048-3m .
\]
In particular \(m\le682\) and \(m\) is even. At \(m=682\) each side has exactly one vertex of degree four or seven and all others have degree five or six. At \(m=680\) the total shortfall below degree five on either side is at most four, since each unit of shortfall costs at least two in \(H\).

## When all even squares meet one vertex

Write \(E\) for the set of even-occupancy squares. Each three-cube contains an even number of members of \(E\), since each edge belongs to two of its six faces. Suppose all of \(E\) contain \(x\). Identify its squares at \(x\) with pairs of the eight directions. Every triple contains an even number of selected pairs. The selected pairs therefore form a cut of the complete graph: fix one direction, label all other directions by their pair indicator with it, and use the triple equation. Toggling precisely the edges at \(x\) in one label class changes the parity on precisely these squares. This produces an odd-square graph \(G_0\) agreeing with the proposed graph away from \(x\). Toggling the entire star preserves oddness, so choose \(G_0\) with old root degree \(a\ge4\).

Let \(A,S\) be the old and new sets of present root directions, put \(s=|S|\), \(T=S\setminus A\) and \(t=|T|\). The proposed graph has 683 edges, and \(G_0\) has \(m=683-s+a\). Thus \(s>a\), \(1\le t\le4\) and \(m=682\) or \(680\). The old degrees of the neighbors in \(T\) satisfy
\[
 \sum_{i\in T}d_{G_0}(x+e_i)\le t(8-s)+\binom t2.
\]
Indeed their edges to the root are all missing in \(G_0\). On a pair \(i\in T,j\in S\cap A\) exactly one old root side is present. Oddness implies that the two remote sides agree, and the new square-free root choice prohibits them from both being present. On a pair of directions in \(T\) the two old root sides are absent, so exactly one remote side is present. Every direction outside \(S\) contributes at most one to each summand.

For \(m=682\) the same sum is at least \(5t-1\), whereas \(s\ge5\) gives the upper bound \(3t+\binom t2<5t-1\) for \(1\le t\le4\). For \(m=680\) the lower bound is \(5t-4\), while \(s\ge7\) and \(3\le t\le4\) give \(t+\binom t2<5t-4\). This rules out concentration at a single vertex.

## A gap in the possible numbers of defects

A nonempty set of squares having even intersection with every three-face in \(Q_d\) has at least \(d-1\) members. A single chosen square lies in \(d-2\) three-faces, and the further squares demanded in these three-faces are distinct.

If the set has size less than \(2(d-2)\), then for each axis it occurs in at most one of the two parallel facets. Otherwise both restrictions are nonempty and each needs at least \(d-2\) members. Choose for each axis the common fixed bit, arbitrarily when there is no square fixing that bit. Every member contains the resulting vertex. The cut argument above gives size \(k(d-k)\). In \(Q_7\) this shows in particular that a nonempty restriction of size less than ten consists of the six squares containing one edge.

In \(Q_8\), \(|E|\) is odd: summing \(1+\text{occupancy}\) modulo two over the 1,792 squares counts every edge seven times. Suppose \(|E|\le15\). The preceding nonconcentration theorem supplies an axis with nonempty restrictions \(E_0,E_1\) in both parallel facets. Each has size at least six, so each has size at most nine and consists of one six-square edge-star. Identify these seven-dimensional facets. Let \(e_0,e_1\) denote the corresponding correcting edges, and let \(C\) consist of the seven-cube edges representing transverse marked squares. The three-face parity equations give
\[
 \partial C=E_0\mathbin\triangle E_1
            =\partial\{e_0\}\mathbin\triangle\partial\{e_1\},
\]
where \(\partial\) selects the squares meeting an edge set oddly. The set \(C\) has positive odd size at most three. Therefore \(C\mathbin\triangle\{e_0\}\mathbin\triangle\{e_1\}\) has positive odd size at most five and meets every square evenly. A nonempty such edge set in \(Q_7\) has at least seven edges: fix one edge and apply the parity equation to each of its six distinct incident squares. This contradiction proves the bound 17.

## What fixing one empty square forces

One may normalize a specified empty square by an isometry. Each of the 15 six-faces containing it then has at most 131 edges by the exact marked-six-cube bound. Each of the six seven-faces containing it is subject to the 22-vacancy cap if it has 304 edges. These local constraints can be imposed jointly when searching for 683 edges.

The edge inequalities for all subcubes and the marked caps alone do not eliminate the fractional edge relaxation at 683. Put weight zero on the four marked sides and \(683/1020\) on every other edge. The total is 683. Every \(d\)-face has weight at most \(d2^{d-1}683/1020\), below the unrestricted caps for \(2\le d\le7\). A six-face containing the marked square has at most \(188\cdot683/1020<131\); for five-faces the marked bound is \(76\cdot683/1020<55\). Every seven-face has weight below 304. This particular witness addresses only the linear edge-count constraints.

* q8_vacancy683.py checks the corner identity on all 2,902 square-free \(Q_3\) graphs with its dimension-adjusted diagonal term, checks the parity-specific moment on every odd-square \(Q_4\), verifies the small-support classification on all \(Q_4\) square boundaries, and replays the finite integer and fractional comparisons.
