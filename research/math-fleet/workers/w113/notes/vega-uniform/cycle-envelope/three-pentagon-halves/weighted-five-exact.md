# Exact sparse-half energy of a weighted five-cycle

Number the vertices of the five-cycle modulo 5. Give them nonnegative real capacities $a_i$ of total one. A half is a vector $0\le x_i\le a_i$ of total $1/2$. Write $m(a)$ for the minimum of the unordered edge energy $E(x)=\sum_i x_i x_{i+1}$. Put $s_i=a_i+a_{i+2}$ and $d_i=1/2-s_i$. Then

$$
m(a)=\min_{i\in\mathbb Z/5}\max(0,d_i)\min(a_i,a_{i+2}).
$$

This formula applies on the entire real capacity simplex, including its boundary. On a blow-up of the five-cycle, use the total capacity in each of the five classes. In particular the formula applies to every weighting supported on any one of the 42 maximal induced blow-ups in the registered Vega graph. Their 324 induced five-cycle blow-up supports are listed by original vertex in the cyclic-fibre certificate. Summing the selected masses within each class preserves both the total mass and the edge energy, since every successive pair of classes forms a complete bipartite graph. Conversely, lift a class allocation $y_i$ by selecting the fraction $y_i/a_i$ of every vertex in that class if $a_i>0$, and zero if $a_i=0$. This proves equality of the attainable costs.

## Attainment

When $s_i\ge1/2$, a half can be selected entirely inside the independent pair $i,i+2$, giving cost zero. Otherwise all $d_i>0$. In this chamber $a_{i+4}=d_i+d_{i+1}>0$ for all $i$. Fill $i,i+2$, then assign the residual $d_i$ to either $i+3$ or $i+4$. Both choices fit. For example, the capacity of the three vertices $i,i+2,i+3$ is $1-s_{i+4}>1/2$, and that of $i,i+2,i+4$ is $1-s_{i+1}>1/2$. The unordered costs are respectively $d_i a_{i+2}$ and $d_i a_i$. Taking the smaller gives exactly the expression displayed above for a minimizing index.

## Lower bound

A minimum exists by compactness. Among its witnesses one can take a vector with at most one strictly intermediate coordinate. If two coordinates are intermediate, vary them in opposite directions until a box constraint is reached. As a function of the transfer amount the energy is affine when the two vertices are nonadjacent and has quadratic coefficient $-1$ when they are adjacent. The lower-energy endpoint of this interval is also a minimum. Repeating this step increases the number of coordinates at their bounds.

For such a minimizing endpoint, moving mass from a positive vertex $h$ to a nonfull nonadjacent vertex $z$ changes the energy by exactly
$$
\epsilon\left(\sum_{v\sim z}x_v-\sum_{v\sim h}x_v\right).
$$
A strictly negative difference contradicts minimality, since any sufficiently small positive transfer fits both bounds.

Work in the chamber where every independent pair has capacity less than one half. No half, and no complement of a half, can be supported on one independent pair. Five positive entries would put the complement on at most one vertex. With four positive entries, let the empty vertex be 0. There must be a unique intermediate vertex $p$, and the complement is supported on $0,p$. These vertices must be adjacent. Reflecting the cycle if necessary gives $p=1$. The permitted move from 3 to 1 then has strictly negative change per unit, (x_2-(x_2+x_4)=-x_4).

With two positive entries, their vertices must be adjacent. The vertex nonadjacent to both has zero neighbor mass and positive capacity. It admits a strictly improving transfer from either occupied vertex. A singleton also cannot carry a half. With three positive entries, an induced two-edge path has the same defect. From its middle vertex, a transfer to a nonneighbor outside the path loses one of its two positive neighbors and gains none. The remaining possible support is an edge and an isolated vertex. The isolated vertex must be full, since otherwise either end of the edge can transfer mass there at strictly lower cost. At least one edge endpoint is full as well, by the choice of a box endpoint. These two full vertices are the independent pair $i,i+2$. All remaining mass lies on a single vertex adjacent to just one of them. Its exact cost is one of the ten values from the attainment argument. This proves the lower bound.

## Sharpness and a quantitative deficit

In the chamber $s_i<1/2$, averaging the cheaper candidate on each of the five pairs gives
$$
m(a)\ \le\ \frac{1}{50}
 -\frac1{10}\sum_i(s_i-2/5)^2
 -\frac1{10}\sum_i d_i\lvert a_i-a_{i+2}\rvert .
$$
Indeed $2\min(a_i,a_{i+2})=s_i-|a_i-a_{i+2}|$ and $\sum_i s_i=2$. Each subtracted term is nonnegative. If the energy reaches $1/50$, then all $s_i=2/5$, and the identity $a_{i+4}=1-s_i-s_{i+1}$ forces every $a_i=1/5$. Conversely balanced capacities make every displayed candidate equal to $1/50$. The heavy independent-pair chamber has minimum zero. Thus the full equality locus within the 42 original support faces consists exactly of the balanced class products, including their shared boundary weights.

## Independent checks

`verify_weighted_five.mjs` certifies all 112 combinatorial endpoint states with at most one intermediate coordinate. It finds 26 forbidden independent supports, 26 forbidden complementary supports, 50 strict nonedge descents, and exactly ten remaining ordered candidates. Its separate coordinate-grid program exhausts every endpoint policy for each capacity vector on denominators 23, 30 and 40, checks an explicit optimizing half, the exact variance identity, and the equality condition using integers. The real proof above covers all weights independently of the grid. Run `node verify_weighted_five.mjs weighted-five-exact.json` in this directory.
