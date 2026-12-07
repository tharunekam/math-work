# The exact physical half in a five-cycle-mappable graph with a full cyclic column

Suppose a positive weighted graph of minimum weighted degree \(1/3\) maps both into a closed cyclic host and into a five-cycle, and a column in the cyclic image has all six sites occupied. Every such graph is either a balanced six-cycle blow-up, or exactly a blow-up of the seven-vertex theta graph consisting of two disjoint three-edge paths and a two-edge path with the same endpoints. For outside mass \(q\), its exact fractional half minimum is
\[
      \beta=\left(\frac16+\frac q2\right)
                 \min\!\left\{\frac q2,\left(\frac16-q\right)_+\right\},
          \qquad 0\le q<1/3 .
\]
Every \(q\) in this interval is feasible. The sharp maximum is \(1/81\), attained exactly at \(q=1/9\). A finite unweighted example with 18 vertices has minimum degree six and an actual nine-vertex half optimum of four edges.

## Classification from the five-cycle walk

Let the full column have mass \(p=1-q\), and let its three opposite pairs have masses \(m_0,m_1,m_2\). All six completed degrees equal \(1/3\), by summing them. Opposite site masses agree. Every allowed pair incident to any of these six sites is therefore completely joined on physical vertices, even if the input omitted edges elsewhere. Every outside vertex joins exactly one of the three opposite pairs, and the corresponding outside class \(O_i\) has weight \(1/3-(p-m_i)/2\). These facts use the original cyclic joins.

Under a map to the five-cycle, a six-cycle has three positive and three negative steps. If a pair of opposite vertices has a common neighbour, the three successive steps between them must have the same sign, because their sum otherwise is \(1\) or \(-1\) and adjacent vertices of the five-cycle have no common neighbour. At most one unordered opposite pair has three successive steps of the same sign. Hence at most one \(O_i\) can be occupied. When \(p=1\), the three outside equations give equal masses on all six sites.

When \(q>0\), exactly one \(O_i\) occurs, and it is independent by its shared shell neighbours. The two empty classes give the two ordinary phase masses \(p-2/3=1/3-q\), so \(q<1/3\). The exceptional pair has phase mass \(4/3-p=1/3+q\). Its sites have individual weight \(a=1/6+q/2\), and each of the four ordinary sites has weight \(b=1/6-q/2\). The common outer class of mass \(q\) is joined to the two exceptional sites. This proves the precise physical description, with no maximality assumption. Conversely, use one complete column followed by a singleton in the required phase. Its ordinary and exceptional shell vertices have degree \(1/3\), and its outside vertices have degree \(1/3+q\). Folding the two length-three paths onto one makes the five-cycle map explicit.

## Cost of a half

The three alternating shell sites have mass \(p/2\). Adjoin \(q/2\) from the common outside class, at cost \(aq/2\). A second selector takes both exceptional sites. For \(q\le1/6\) supplement by \(1/6-q\) from one ordinary site, at cost \(a(1/6-q)\). For \(q\ge1/6\) a half fits inside the exceptional pair and costs zero. The smaller construction gives the formula claimed.

For the matching lower bound it suffices to check a fully selected subset and at most one additional partly selected site, since the energy is concave along transfers between two partly selected sites. Here is a finite exact verification valid on the entire continuum of masses. Choose each split index \(j\) in turn, then each subset of the other six indices. If \(w_i\) denotes its affine site weight, assign \(x_i=w_i\) on this subset, zero at the other unsplit sites, and \(x_j=1/2-\sum_{i\ne j}x_i\). The feasible range is the intersection of \(0\le x_j\le w_j\) with each of \([0,1/9],[1/9,1/6],[1/6,1/3]\). On each nonempty interval subtract the asserted branch value from the exact sum of the eight physical products. Test the two endpoints and the stationary point if the difference is a convex quadratic with an interior minimum. The [standalone rational replay](verify_theta_cyclic.py) checks all 448 descriptions, resulting in 638 nonempty intervals and one additional interior extremum. The [receipt](theta-cyclic-replay.json) also records the independent census of all twenty closed six-step sign words.

The first branch increases strictly, the middle branch decreases strictly, and both equal \(1/81\) at \(q=1/9\). In the 18-vertex equality graph the two exceptional fibres have size four, the four ordinary fibres have size two, and the outside fibre has size two. The displayed alternating construction selects nine whole vertices with four edges and the proved fractional lower bound is four.
