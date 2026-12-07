# A quadratic run bound for the known white density inequality

For a nonconstant spatial and temporal periodic Rule 30 orbit, let $A$ be the area of a whole period rectangle and $W$ its white population. List every horizontal black run in each row of the rectangle, counting each circular run once. Write $b$ for its length and $g$ for the length of the following white gap. Then
$$
 16(5W-2A)\ \ge\ \sum_{\rm runs}\bigl((b-3)^2+4|g-2|\bigr).
$$
This controls the squared deviation of the black run lengths as the known lower white density $2/5$ is approached. At exact equality in the density bound, every row repeats the word 11100 up to rotation. The exceptional all-white cycle exceeds the lower density bound and has no black runs.

To prove the estimate, sum the local balance law of HORIZONTAL-CAPS.md at each spatial center and throughout a time period. The distance terms cancel. Thus the total of all horizontal cap depths equals $W$. The centers associated with a fixed black run have anchors one site to their left inside that run. Their individual contributions, from left to right within the run, are $\min(j+1,b-j-1+\epsilon)$ for $0\le j<b$, where $\epsilon=1$ if $g=1$ and zero otherwise. Their sum is $F(b,g)=\lfloor(b+\epsilon)^2/4\rfloor$. Hence $\sum F=W=\sum g$ and $\sum b=A-W$.

For $\Delta=3F+3g-4b$ one has $8\Delta\ge (b-3)^2+4|g-2|$. For $g\ge2$ use $4F\ge b^2-1$ and subtract the proposed right side. The remainder is at least $(b-3)(5b-11)+20(g-2)$, which is nonnegative for integral $b\ge1$. For $g=1$ use $4F\ge b^2+2b$ and obtain the strictly positive lower bound $5b^2-14b+11$ for the remainder. Summation gives the result.

There is an endpoint term for a finite seed. In each nonempty finite row, use only the interval from its leftmost to its rightmost black point and give its last black run a virtual following gap of length two. Let $D(t)$ be the sum in this interval of distances to the nearest black site. In terms of **actual** finite white gaps it equals $\sum_g\lfloor(g+1)^2/4\rfloor$. The virtual gap contributes nothing to $D$. The extremal output sites are black. At age $t$ the centers contributing nonzero cap depths all lie in the true occupied span: the extra center one site to the right of the final black point has zero depth. The exact sum of the local balance therefore gives $\sum F=W(t)+D(t+1)-D(t)$ for this single row. For the singleton, if $W_\triangle(N)$ counts white cells over the first $N$ true rows,
$$
 \sum_{t<N,\,\mathrm{runs}}\Delta
   = 2(5W_\triangle(N)-2N^2)+6N+3D(N).
$$
The term $D(N)$ can be large, so the periodic estimate cannot simply be copied to an arbitrary finite cutoff. The program checks the one-step identities on all 32,768 black-ended binary rows of lengths one through sixteen. The period result and the finite boundary identity have independent mathematical review at the indicated scope; this supplemental arithmetic has no Lean receipt.

The earlier [row-run argument](https://github.com/lhallee/rule30-open/blob/a3b4a64f8423bbc8380149a021f39e528b4ea189/negative-results/structure/black-density-from-row-runs.md) supplies the black-run origins and unique disjoint white triangles. The present formula keeps their exact areas and a quadratic excess term on each run. The [2/5 theorem](https://github.com/lhallee/rule30-open/blob/a3b4a64f8423bbc8380149a021f39e528b4ea189/Rule30Open/Foundations/RowWhiteDensity.md) and the [sponsor's sharp stationary bulk bound](https://github.com/WolframInstitute/Rule30PrizeKit/blob/46066f978db53af2857705061b9e08fad91203bb/lean/Ruliology/CellularAutomata/Rule30BulkStationaryDensity.lean) predate this check.
