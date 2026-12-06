# A sharp density and minimum-weight estimate for every real Vega16 weighting

Let w be any normalized nonnegative weighting on the original sixteen vertices, let δ=min_i w_i, and let E denote unordered edge energy. Let m(w) be the least original half energy. Then

    m(w) ≤ [E(w) − 25δ² − δ(1−16δ)/9]/4.

Consequently E(w)≤2/25+25δ²+δ(1−16δ)/9 guarantees an original half of cost at most 1/50. The coefficient 25 in the estimate m(w)≤[E(w)−25δ²]/4 is sharp. Equality in that latter estimate holds exactly at uniform and on weights supported on independent sets.

### A single original bisection

Give the vertices of mask 27000 sign +1 and the rest sign −1, writing z for this vector. The sixteen signs sum to zero. The two sides have four original internal edges apiece and thirty-three crossing edges, so E(z)=−25. For the original adjacency matrix A, the coordinates of k=A z are

    (5,5,3,−3,−5,−5,−1,1,−2,2,1,−6,6,−1,−2,2).

The eight positive and eight negative entries sum to zero. The attached checker reconstructs these integers on the registered original labeling and independently checks the minimum of four internal edges on all 12,870 balanced integral selectors.

### Two guaranteed gains

Write h_i=w_i−δ and H=Σh_i=1−16δ. The complementary selectors s±=(w±δz)/2 are both feasible and have mass one half. Their unordered energies equal

    [E(w) − 25δ² ± δ Σ_i h_i k_i]/4.

For any two distinct vertices i and j both selectors can change by any t(e_i−e_j) with |t|≤min(h_i,h_j)/2. Put g±=(As±)_i−(As±)_j. The energy change is t g±−A_ij t² because the original graph is simple. For each selector, choose the sign of t opposite its g±. The two resulting mean costs improve on the old mean by at least

    min(h_i,h_j)(|g+|+|g−|)/4 ≥ δ |k_i−k_j| min(h_i,h_j)/4.

The minimum among all feasible selectors therefore improves on [E(w)−25δ²]/4 by at least δM/4, where

    M = max(|Σ h_i k_i|, max_{i,j} |k_i−k_j| min(h_i,h_j)).

### The uniform gain fraction

Choose a vertex i with greatest h_i and reverse the sign of z when necessary to have k_i>0. For each of the eight negative vertices j,

    (1+|k_j|) h_j ≤ |k_i−k_j| min(h_i,h_j) ≤ M.

Since k_j≥1 at every positive vertex,

    H ≤ Σ_j h_j k_j + Σ_{k_j<0} (1+|k_j|)h_j ≤ 9M.

This proves the estimate. The fraction 1/9 is attained in this auxiliary inequality for the single cut and the two displayed gains. To see this, set h_j=1/(1+|k_j|) at every negative vertex. Put all remaining positive excess on a vertex i with k_i=1, taking h_i=1+Σ_{k_j<0}|k_j|h_j. Then H=9 and both the drift and maximal two-vertex gain equal one. The certificate records a common integer scaling of this example. Sharpness of the auxiliary inequality does not assert optimality of all possible original physical selectors.

### Equality of the sharp relative-density bound

For 0<δ<1/16 the extra term δ(1−16δ)/9 is positive. At δ=1/16 the only weighting is uniform. Every real half on uniform can be rounded to an integral eight-subset without increasing unordered energy: along a transfer between two unsaturated coordinates the quadratic has coefficient −A_ij≤0, so one feasible endpoint is at least as good. Each step saturates a coordinate. The verified eight-subset minimum is 4/256, which equals [41/256−25/256]/4.

At δ=0, if uv is any edge whose two endpoints have positive weight, start at w/2 and transfer ±min(w_u,w_v)/2 between them. One orientation has nonpositive linear term and both save the positive square on uv. Thus m(w)<E(w)/4. On independent support all feasible energies vanish.

These statements use no density, chamber, or symmetry hypothesis on the weighting; the sole fixed input is the original sixteen-vertex graph.
