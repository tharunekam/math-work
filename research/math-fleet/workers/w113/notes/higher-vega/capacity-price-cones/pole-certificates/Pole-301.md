# The unrestricted Vega16 pole cone with all three core groups eligible

In the [original 302-orbit price forest](../Price-cones-full-Vega16.md), the entire closure of representative **301** (zero-based, owner \(I=27136\), eligible set \(U=255\)) has a physical half of unordered edge energy at most \(1/50\). This holds at every normalized weighting of this closed cone, including zero capacities, and on its physical automorphism orbit.

Write \(A=w(I)\) for the weight of the pole neighborhood \(I=\{9,11,13,14\}\), \(R=1/2-A\), \(I'=\{8,10,12,15\}\), and \(p=\sum_{i=0}^7w_i\). The two exterior sets are independent and partition the eight exterior sites. The original maximum-set choice gives \(w(I')\le A\), hence \(p\ge2R\). The independent-set bound in the forest is \(A\le2/5\), so \(R\ge1/10\). We keep all of \(I\) and fill the remaining mass \(R\) using the eight original core sites.

The independent core groups \(G_0=\{0,1,2\},G_1=\{3,4,5\},G_2=\{6,7\}\) have masses \(t_i\). Every site in the corresponding group has exactly one neighbor in \(I\), of weight \(r_i=w_{11},w_9,w_{13}\), respectively. Thus \(\sum r_i\le A\). The three original positive eligibility rows of \(U=255\) are
\[
                 r_i\le2A-3/5=2/5-2R .
\]
The failed-fill inequalities bound \(w(I)+w(J)\le1/2\) for each maximal independent subset \(J\) of the eligible core. Every \(G_i\) is contained in one of these \(J\), so \(t_i\le R\). Since \(\sum t_i=p\ge2R\), every pair of groups has combined capacity at least \(R\).

## A Wagner-core fill for \(R\ge1/8\)

The induced graph on core sites \(0,\ldots,7\) is exactly the eight-site Andrásfai graph: cyclic differences 3, 4 and 5 are its edges. By the [degree-free weighted Andrásfai sparse-half bound](../../minimum-degree/Five-cycle-stability.md), it has a core half of mass \(p/2\) and internal cost at most \(p^2/50\). Scale this selection down by \(2R/p\). The result respects the original capacities, has mass \(R\), and costs at most \(2R^2/25\) internally. The edge cost to all of \(I\) is at most \(R(2/5-2R)\). The remaining margin is
\[
       1/50-R(2/5-2R)-2R^2/25=(12R-1)(8R-1)/50\ge0 .
\]

More generally, on **any** pole cone, the same construction can use any core subset of mass at least \(2R\) if the maximum of its three relevant prices is \(M\) and \(50RM+4R^2\le1\). For example, on representative 296 (\(U=0\)) all prices instead satisfy \(r_i\ge2/5-2R\). Since their sum is at most \(A\), each is at most \(3R-3/10\). The core construction therefore proves this whole subregion for \(R\le1/7\), using \(1/50-R(3R-3/10)-2R^2/25=(1-7R)(22R+1)/50\).

## A two-group fill for \(1/10\le R\le1/8\)

For any distinct \(i,j\), one may select all of \(G_i\) and \(R-t_i\) from \(G_j\), in addition to \(I\). Bound all selected cross-group pairs as if they were edges; each group is internally independent. Put
\[
 b_i=1-t_i/R,\quad z_i={1/(50R)-r_i\over R},\quad
 s=1-{1\over10R},\quad v=2s^2 .
\]
Here \(0\le s\le1/5\), \(0\le b_i\le1\), \(\sum b_i\le1\) and \(z_i\ge v\) by the eligibility prices. The directed selector \(i\to j\) succeeds as soon as
\[
              (1-b_i)z_i+b_i z_j\ge b_i(1-b_i).
\]
Indeed the original cost is at most \(R((1-b_i)r_i+b_i r_j)+R^2b_i(1-b_i)\).

Suppose every directed selector fails. A zero \(b_i\) succeeds immediately, and \(b_i=1\) forces another \(b_j=0\). Thus \(0<b_i<1\). The failure and \(z_i,z_j\ge v\) imply \(b_i(1-b_i)>v\), in particular \(b_i>v\). Write \(u_i=z_i-v\ge0\). Dividing the strict failure by \(1-b_i\) gives
\[
             u_i+{b_i\over1-b_i}u_j<b_i-{v\over1-b_i}.
\]
Sum over the three directed edges of a cycle. The left side is at least \(\sum u_i/(1-v)\), since \(b_i/(1-b_i)\ge v/(1-v)\). For \(0\le b<1\) the elementary tangent inequality
\[
  {1\over1-b}\ge {3\over4}+{9b\over4}
\]
follows by multiplying through by \(4(1-b)\) and using \((1-3b)^2\ge0\). The summed right side is therefore at most \(1-9v/2\), using \(\sum b_i\le1\) and \(1-9v/4\ge0\). Consequently
\[
             \sum z_i<3v+(1-v)(1-9v/2)=1-5v/2+9v^2/2.
\]
On the other hand \(\sum r_i\le A\) gives
\[
           \sum z_i\ge{3\over50R^2}-{1/2-R\over R}=2-7s+6s^2.
\]
The difference between this lower and the asserted strict upper is \(1-7s+11s^2-18s^4\). Its derivative on \([0,1/5]\) is at most \(-7+22/5<0\), and its value at \(1/5\) equals \(7/625>0\). This contradiction supplies a genuine directed selector on every weighting in the range. The two ranges cover the entire cone.

[Exact forest, adjacency and scalar replay](verify-pole-301.mjs) · [Replay output](pole-301-replay.json).
