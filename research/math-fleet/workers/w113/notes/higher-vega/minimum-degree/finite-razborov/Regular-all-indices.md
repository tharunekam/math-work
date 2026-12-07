# A uniform sparse-half bound and exact profile algorithm for the regular Vega family

Let \(i\ge2\), and let \(c,p\in\{0,1\}\). Write \(a=3i-2\). In the Vega graph of index \(i\), omit the ground vertex \(2i-1\) when \(c=1\) and the odd pole when \(p=1\). All four variants have positive integral weights on every surviving site, total \(K=9a-1-3(c+p)\), and weighted degree \(3a-c-p\) at every such site. The normalized minimum unordered edge weight of a continuous half is strictly less than \(1/54\) for every index and every variant.

The code `regular_vega_half.py` evaluates the exact minimum for any specified index and either deletion. Its running time is polynomial in \(i\). The four simple quadratic upper formulas below coincide with the true minima for every variant at \(i=3,4,5\). The infinite-family theorem establishes the upper bounds; equality to these formulas for all larger indices requires a matching lower proof.

## Original graph and regular weights

The ground graph has \(3i-1\) sites. Increasing ground indices \(u<v\) are adjacent when \(i\le v-u\le2i-1\). Split them into the consecutive blocks \(A,B,C\) of lengths \(i,i,i-1\). Each ground site in block \(g=0,1,2\) sees hexagon sites \(g\) and \(g+3\). Add the six cyclic hexagon edges, the even pole joined to hexagon sites \(0,2,4\), the odd pole joined to sites \(1,3,5\), and the edge between poles.

The undeleted ground weights are three except for ground sites 0 and \(2i-1\), which have weight one. The hexagon weights are \((a,a,a-1,a,a,a-1)\) and both poles have weight one. The full ground blocks have masses \(a,a,a-1\). A ground vertex has \(i\) ground neighbors. Those in the first two blocks see exactly one of the two light sites, while those in the last block see neither. Adding its two hexagon neighbors gives degree \(3a\) in every case. The hexagon and pole rows have the same degree by their displayed adjacencies.

For the pole deletion decrease each odd hexagon weight by one, increase the even pole by one, and set the odd pole to zero. Every surviving degree decreases by one. Each ground row sees one odd hexagon site, each even hexagon site gains one from its pole and loses two from its odd neighbors, each odd hexagon site loses its pole, and the remaining pole loses its opposite.

For the ground deletion add one to ground site 0, subtract one at \(i-1\) and \(2i-1\), and subtract one from hexagon sites 1 and 4. The latter ground site is thereby removed. Every ground vertex in \(A\) sees the removed \(B\) endpoint. The surviving \(B\) vertices see the gained unit at ground 0 and lose two units at their two hexagon neighbors. Every \(C\) vertex sees the lost unit at \(i-1\). The adjustments to each hexagon row and each pole row are also exactly minus one. The two operations add linearly and commute.

## A common explicit half

Take all ground mass in \(A\), all of hexagon sites 1, 2 and 4, and \(r=(a+1-p+c)/2\) units of hexagon site 5. This gives mass \(K/2\) since block \(A\) has weight \(a\). It fits site 5 for every \(i\ge3\) and for three of the four index-two choices. The only edges are between sites 1 and 2 and between sites 4 and 5. Its unordered raw cost is
\[
E=(a-p-c)(a-1)+(a-c)(a+1-p+c)/2.
\]

| Ground deletion \(c\) | Pole deletion \(p\) | Explicit raw cost \(E\) | \(K^2-54 E\) |
|---:|---:|---:|---:|
|0|0| \(a(3a-1)/2\) | \(9a+1\) |
|0|1| \((3a^2-4a+2)/2\) | \(36a-38\) |
|1|0| \(3a(a-1)/2\) | \(9a+16\) |
|1|1| \(3(a-1)^2/2\) | \(36a-32\) |

All four gaps in the table are positive. The exceptional \(i=2,c=p=1\) graph has the independently certified Grötzsch minimum \(15/841<1/54\). At index two the four actual raw minima in table order are 22, 17, 17 and 15.

## Why the exact evaluator is polynomial

A box half can be moved to a minimum with at most one strictly fractional class. When two coordinates are strictly fractional, transfer mass between them. The unordered energy on the allowed transfer segment is affine for a nonedge and strictly concave for an edge, so an endpoint has no greater energy. Iteration fixes an additional coordinate each time. As the weights are integers, every remaining pivot uses an integer number of doubled mass units.

Process the three ground blocks together, from local position 0 up to \(i-1\). The last \(C\)-entry is absent. Let the prior doubled selected totals be \(A,B,C\) and the currently chosen doubled amounts be \(x,y,z\). The new doubled-coordinate cost is precisely
\[
y(A+x)+z(B+y)+xC .
\]
Indeed an \(A\)-to-\(B\) edge occurs when the \(B\) position is at least the \(A\) position; the same relation holds from \(B\) to \(C\). A \(C\)-to-\(A\) edge occurs only when the \(A\) position is strictly later. This counts each actual ground edge exactly once.

For each triple of accumulated masses, keep its least cost and a flag indicating whether a strictly fractional ground site has already been used. Each of the three current capacities is at most six doubled units, so the number of transitions from a state is bounded independently of \(i\). The endpoint reduction permits pruning states with two strict fractions. There are \(O(i^3)\) possible states per layer and \(i\) layers. The external hexagon and poles have at most eight sites. Fix their full subset and optional one pivot; its required mass is fixed by the ground state and total half constraint. The connections to the ground sites depend only on the three block totals, and are evaluated exactly. Thus the recurrence takes \(O(i^4)\) integer operations with \(O(i^3)\) integer words of storage. Python uses arbitrary-precision integer costs and returns an exact rational result.

Example: `python3 regular_vega_half.py 5 --core-deleted 1 --pole-deleted 0` computes the true minimum \(234/113^2\) for that variant. `verify-regular-small.mjs` is a separate direct full-mask enumeration over all original physical vertices at the first four indices. The four original index-three extremal graphs and their full real minimizing loci are independently identified in [Regular-original-Vega-three.md](Regular-original-Vega-three.md).
