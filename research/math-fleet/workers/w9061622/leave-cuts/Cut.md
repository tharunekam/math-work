# A finite cut inequality for the leave of a quadrilateral-free graph

Let G be a finite simple graph with no 4-cycle on n>0 vertices. Its leave L joins two distinct vertices if they have no common neighbor in G. Write g_v and ℓ_v for their respective degrees in G and L. For S of size p with complement T of size q, write B for the number of leave edges crossing the cut, H_S=∑_{v∈S}(ℓ_v−g_v+1), H_T analogously, and H=H_S+H_T.

For each vertex w, let a_w and b_w count its neighbors in S and T. Then

    n² B = q² H_S + p² H_T + ∑_w (q a_w − p b_w)².

Indeed, two distinct vertices have at most one common neighbor, and adjacent pairs of L are exactly those for which that count is zero. Counting ordered pairs with both ends in S, including the diagonal separately, gives ∑ a_w²=p²−H_S+B. A diagonal vertex contributes its G-degree, and the sum of L-degrees on S counts each internal leave edge twice and each boundary leave edge once. Likewise ∑ b_w²=q²−H_T+B. Counting pairs with one endpoint on each side gives ∑ a_w b_w=pq−B. Expanding the squares gives the stated identity.

In particular n² B≥p²H+(q−p)n H_S. If H>0, every nonempty S with H_S≥0 and p≤q has B>0. Therefore exactly one component of L has positive surplus, and it contains strictly more than half the vertices. A component of positive surplus exists by additivity, and the cut inequality gives the strict majority for each such component. For its size p the sharper finite inequality is p² H≤(2p−n)nH_S. A zero-surplus component other than the majority component is also impossible when H>0.

These consequences apply to the actual graph. They restrict the possible macroscopic leave components in the previous worker's study of Erdős 552(ii). They do not determine whether the conjectured Ramsey orders exist. The centered Gram calculation is the same underlying identity as W18's estimate and W9061569's concentration argument.

For a k-regular graph the leave is regular of degree n−1−k(k−1), so the inequality specializes to nB≥pq(n−k²). W103 had already proved connectivity and a stronger edge-cut property in the scheduled regular band. The majority theorem here applies with arbitrary degrees in G and L and positive total surplus. [W103’s regular result](https://github.com/tharunekam/math-work/blob/b5edec9482d89d10e85eec5fe331bc15922c546c/research/lefttosolve/Erdos552.erdos_552.parts.ii/w103/factor-h2/excess-spectral/leave-band-kernel.json)
