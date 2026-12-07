# Preserving a rounded frame while reducing several active diagonals to one

Suppose a finite maximal triangle-free graph on \(n=3k+r,\ r=1,2\), with \(\delta\ge k\), has an induced six-cycle whose landmarks are seen at most twice per vertex. Use its ideal normal nine-class coordinates \(t_0,t_1,t_2,U_i=t_i+1/3-\sum t_j\) from the [exact defect count](Rounded-six-landmark-defects.md). Assume \(U_i\ge\rho>0\) for every \(i\). Assume also that for each initially active outer phase \(i\), the coordinates \(6(t_i,\max_{j\ne i}t_j,\min_{j\ne i}t_j)\) belong to [the closed one-active middle polytope](one-active-certificate/one-active-uniform-gap.json). This hypothesis tests only the initially active indices; none of the reductions can create a new active index.

Put
\[
                  A_\rho=\frac{16(1+15/\rho)}{\rho},\qquad F_\rho=1+A_\rho .
\]
**For one, two or three initially active outer diagonals, a genuine strict ordinary sparse floor-half exists whenever**
\[
           \frac nr\ \ge\ \frac{23}{6}F_\rho^2\max(4/\rho,110000).
\]
For just one initially active the substantially better \(n/r\ge32456\) is already known. The loss here is a uniform finite bound to handle sparse outer diagonals, independently of their edge strengths.

### A cover of one diagonal preserves all nine class masses

Start with the ideal nine-class weight on the original normal vertices and zero on exceptions. Its total variation distance to the true uniform weighting is at most \(7r/(2n)\), and each original vertex, including an exception, has degree at least \(1/3-e_0\) in its original neighborhood, where \(e_0=23r/(6n)\).

Maintain the nine ideal class masses exactly while changing the distribution inside some outer classes. Let \(e\) bound both the current degree deficit of **every original vertex** and the total variation distance to the original uniform weighting. If at least two outer phases are active, the argument for [the interval bound](Measured-active-interval-stability.md) applies as follows. A matched endpoint lacking a true own-phase internal neighbor gives a singleton with an original independent neighborhood that misses at most \(2e\) opposite core mass. Otherwise the needed outer endpoints have normal neighbors. Completing the surviving core pairs monotonically makes the threshold proof applicable. With three active phases, some original active or core pair then has edge integral at most \(7e\); with two active, there is either an available physical half of ideal energy at most \(1/64+29e/3\), or a pair of edge integral at most \(15e\). A half in the completed core also bounds the original uncompleted graph. When a pair is small, continue working with the original graph, leaving all its edges fixed.

The [outer-cover bound](Stable-two-active-half.md) now gives an active diagonal whose vertices of horizontal degree at least \((U_i-2e)/2\) cover every positive-weight edge of that diagonal. If \(e\le\rho/4\), their mass is at most \(A_\rho e\). Set the weight of this cover to zero. In each of its two outer classes redistribute the removed mass among vertices outside the cover. Both residual classes contain their designated matching-isolated landmark with positive weight: the cover threshold is positive and a designated landmark is never on a matching edge. One may simply put all the removed mass on that class's landmark.

This operation changes total variation by at most \(A_\rho e\). It keeps every old label, all three inner classes, every singleton witness, every ideal class mass and the location of every graph edge. It keeps a positive weight on all inner vertices. The lower bound on the degree of each original vertex becomes \(1/3-F_\rho e\), while the total variation to uniform becomes at most \(F_\rho e\). The operation removes exactly the chosen active phase in the positive-weight support. Distinct active diagonals use disjoint outer classes, and the landmark to which mass is redistributed has no horizontal neighbor. For horizontal degrees on positive vertices in later iterations one may ignore the zero-weight cover vertices. The original maximal graph remains available to choose common neighbors of the designated landmarks, and those normal common neighbors are internal vertices whose weights have never been changed.

At most two such operations reduce to one active phase, unless the direct two-active half already applies. Uniformly \(e\le F_\rho^2e_0\le\min(\rho/4,1/110000)\). A direct two-active half survives transport to the uniform weights since its extra energy is at most \(e/2\).

### The middle one-active proof with a generic degree deficit

The final normal parameter triple is identical to the original triple at the chosen active orientation. The original middle atlas can be used for the now nonuniform distribution *inside* a normal class: the physical selectors use the class-conditional distributions, and the degree and saturation arguments apply to the actual vertices. For a matching endpoint without a true internal neighbor, its original singleton common neighbor still has degree at least \(1/3-e\) by the maintained deficit, giving the full exceptional-neighborhood bound as in [the robust endpoint proof](Rounded-six-landmark-selector-atlas.md).

To exhibit a uniform margin, the 78 mixture and two passive selectors need only the final \(e/2\) transport. The 100 complement selectors pay at most \(e/3+e/2\), and the 58 endpoint selectors pay at most \(2e(1/4+1/6)+e/2=4e/3\). Their original respective maxima are
\[
 7352922972377/368640000000000,\quad 457/23040,\quad
 2291/115200,\quad 73373/3686400 .
\]
The opposite-empty structural selector costs at most \(31/2048+e/2\). For an occupied opposite pair the scalar-deficit version of the 16-site rounding at immutable `55687eca6f29614f2b23e354036630bde0746ce4` has \(L^1\) error at most \(452e\), regardless of the origin of the degree deficit. All its chart inequalities survive because \(7e<1/768\). It costs at most \(17/900+(452/4+1/2)e\) after both transports. Every listed number is strictly less than \(1/50\) at \(e\le1/110000\). Clip and fill in the original uncompleted graph and round the resulting uniform fractional half to an ordinary set of \(\lfloor n/2\rfloor\) vertices. The [rational margin replay](rounded-multiactive-middle-replay.json) records the strict gaps.
