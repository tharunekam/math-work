# Directed cycles at the extremal poles of a unique sink orientation

Use the parity orientation from *weighted_uso_extrema.md*. Let \(O_i(x)\) be the outgoing bit, \(d(x)=|O(x)|\), and \(\sigma(x)=(-1)^{|x|}\). On a cube orientation with a unique sink in every face (a USO), the outmap is a bijection, and every face has a unique source as well. For nonnegative weights \(a_i\), write \(W=\sum_i a_i\), \(M=\max_i a_i\), \(S_a(y)=\sum_i a_i(2y_i-1)\), and
\[
 B(a)=\sum_y|S_a(y)|,\qquad L_a(O)=\sum_x \sigma(x)S_a(O(x)).
\]
The weighted USO extremum is \(B(a)\). In particular its deficit is exactly
\[
 B(a)-L_a(O)=\sum_x\bigl(|S_a(O(x))|-\sigma(x)S_a(O(x))\bigr).
\]
Each summand is nonnegative. For unit weights the difference between the extremal and actual numbers of retained edges is one fourth of this deficit. This note concerns orientations with the unique sink property in every face.

## Odd dimensions at equality

Suppose \(n\ge3\) is odd and the unit-weight extremum is attained. At the source \(s\), \(d(s)=n\), so equality forces \(s\) to have even parity. Every neighbor \(v_i=s\oplus e_i\) then has odd parity and \(d(v_i)\le(n-1)/2\). Write \(v_{ij}=s\oplus e_i\oplus e_j\). In the square on \(i,j\), at least one of \(v_i,v_j\) points toward \(v_{ij}\), since otherwise both neighbors are sinks of that square. All outgoing edges from all \(v_i\) are of this form. Consequently
\[
 {n\choose2}\ \le\ \sum_i d(v_i)\ \le\ n(n-1)/2.
\]
Equality forces exactly one outgoing edge toward \(v_{ij}\) for each pair, and every \(v_i\) has outdegree \((n-1)/2\). Direct \(i\to j\) when \(v_i\to v_{ij}\to v_j\). The directions form a regular tournament.

A cyclic triangle of this tournament gives a directed hexagon through the corresponding three neighbors and three two-coordinate vertices. Conversely, a transitive triple has an earliest tournament vertex whose corresponding neighbor has just one incoming edge on the three-face, from \(s\). Its final vertex corresponds to a sink. A directed cycle would have to avoid the source, that earliest neighbor, and the sink. At most five vertices remain. The cube is bipartite, and a directed four-cycle would violate the unique sink property on its square. Thus precisely the cyclic triangles give cyclic three-faces at \(s\).

Each transitive tournament triple is counted once by choosing two outneighbors of its first vertex. Hence the exact number of cyclic three-faces incident to the source is
\[
 {n\choose3}-n{(n-1)/2\choose2}=\frac{n(n^2-1)}{24}.
\]
The same count holds at the unique sink. Indeed, its neighbors have even parity and original outdegree at least \((n+1)/2\), so in the reversed orientation they satisfy the identical upper bound \((n-1)/2\). At either pole the cyclic fraction is \((n+1)/(4(n-2))\).

## Acyclic orientations

In any acyclic USO on a \(k\)-face, choose the earliest, in a topological order, among the neighbors of its source. This neighbor has precisely \(k-1\) outgoing edges within the face. Otherwise some \(v_{ij}\) points to it. The other neighbor \(v_j\) must point to \(v_{ij}\) to prevent two sinks in that square, which places \(v_j\) earlier. Reversing the orientation gives a neighbor of the sink having precisely one outgoing edge within the face.

Take \(n\ge3\) and \(W>2M\). At the full source the weighted score is \(W\), and at its earliest neighbor it is at least \(W-2M\). Their opposite parities force a combined deficit of at least \(2(W-2M)\). At the sink and its corresponding neighbor the scores are at most \(-(W-2M)\), giving the same lower bound. These four vertices are distinct since their outdegrees are \(n,n-1,0,1\). Therefore
\[
              B(a)-L_a(O)\ \ge\ 4(W-2M)
\]
for every acyclic USO.

Conversely, if some \(a_i=M\ge W/2\), the USO bound normalized by \(2^n\) equals \(M\). This follows by conditioning on all signs except the \(i\)-th. It is achieved by an acyclic USO. Use outgoing bits \(O_j(x)=x_j\) for \(j\ne i\), and set \(O_i(x)=1\) precisely when \(x\) is even. Every directed step outside \(i\) strictly decreases the sum of those other bits. Each isolated \(i\)-edge is oriented consistently, so a directed cycle is impossible. In a face each free ordinary bit must be zero at a sink, after which the free \(i\)-bit, if present, is uniquely determined. All \(i\)-edges are retained. For \(n\ge2\), each ordinary row has exactly half its edges retained, since toggling the \(i\)-coordinate reverses parity and preserves its outgoing bit. The one-dimensional case is immediate. Thus for nonnegative weights and \(n\ge1\), an acyclic USO attains the full directional bound **if and only if** some coordinate has at least half the total weight.

For unit weights one can apply the pole argument separately in each member of a partition into \(2^c\) faces of codimension \(c\). The local source and its chosen neighbor have global outdegrees at least \(n-c,n-c-1\); the corresponding two at the local sink have outdegrees at most \(c,c+1\). Whenever \(n-2c-2>0\), the four within-face outdegrees are distinct, and the opposite parities in each pair force a signed deficit of at least \(4(n-2c-2)\). In edge counts this gives
\[
 |E_{\mathrm{USO},\max}(n)|-|E(O)|\ \ge\ 2^c(n-2c-2).
\]
In particular, every attaining orientation in dimension \(n\ge3\) contains a directed cycle. These bounds concern the acyclic subclass and do not assert its exact unit-weight edge maximum.

## A dimension-uniform deficit for acyclic USOs

The same argument applies at **every** vertex \(v\) in the face whose free directions are the outgoing directions at \(v\). Here \(v\) is a source. Order its \(d=d(v)\) outgoing neighbors \(u_1,\ldots,u_d\) by a topological order. For every \(r<s\), the edge of their square incident to \(u_r\), other than \(v u_r\), points away from \(u_r\). Otherwise \(u_s\) reaches \(u_r\) through the opposite square corner, or the face has two sinks. Consequently \(d(u_r)\ge d-r\).

Put \(m=n/2\), \(h(v)=|d(v)-m|\), and call a vertex bad if \(\sigma(v)(d(v)-m)<0\). The unit-weight deficit in the **number of edges** is
\[
                         \Delta=\sum_{\text{bad }v} h(v).
\]
Consider each even vertex \(v\) with \(d(v)>m\), writing \(h=h(v)\). The sum of positive excesses \(d(u)-m\) over its outgoing neighbors is at least \(\sum_{r\ge1}(h-r)_+\ge h(h-1)/2\). For integral \(h\) this last inequality is equality. For half-integral \(h\) the sum is \((h-1/2)^2/2\). Each odd vertex \(u\) counted in the sum on the neighbors is bad and receives at most \(m-h(u)\) edges. Reverse the orientation and repeat for the odd vertices with original degree below \(m\). These two counts concern disjoint types of bad vertices, and give
\[
 \sum_{\mathrm{good}\ v} h(v)(h(v)-1)
       \le 2\sum_{\mathrm{bad}\ v}(m-h(v))h(v).
\]
Add the bad terms to both sides and drop the resulting nonpositive term \(-\sum_{\rm bad}h(v)^2\) on the right. The uniform outmap makes \(d(v)\) binomial for a uniform vertex, so \(\sum_v h(v)^2=2^n n/4\). For \(n\ge2\) it follows that
\[
 \Delta\ \ge\ \frac{\sum_v (h(v)^2-h(v))}{n-1}
  = \frac{2^n}{n-1}\left(\frac n4-\frac12
     \mathbb E\left|\sum_{i=1}^n\epsilon_i\right|\right),
\]
where the \(\epsilon_i\) are independent uniform signs. Since the expectation is at most \(\sqrt n\), this bound is \((1-o(1))2^{n-2}\) edges. In normalized edge density the deficit is at least \((1-o(1))/(2n)\).

The neighbor inequality for an even vertex used only the exclusion of a square with both odd neighbors as sinks, which would be a fully retained square. For an odd vertex in the reversed orientation the excluded square has both even neighbors as original sources, again fully retained. Thus the inequality involving \(\sum_{\rm good}h(h-1)\) holds for **any square-free graph with acyclic parity orientation**, even when the outmap distribution is not binomial.

This local obstruction has an equivalent description for arbitrary square-free graphs. At any vertex \(v\) let \(R\) be its set of retained directions, \(d=|R|\), and \(v_i=v\oplus e_i\). On \(R\) put the arc \(j\to i\) if the outer corner \(v\oplus e_i\oplus e_j\) is retained to \(v_i\). The opposite arc is then forbidden by square-freeness. The indegree at \(i\) is at least \(d+\deg_G(v_i)-n-1\), since apart from \(v\) there are only \(n-d\) directions outside \(R\). A directed cycle here lifts to a cycle alternating retained and missing cube edges through the associated neighbors and outer corners. It is directed in the parity orientation in one of its two traversals. If that orientation is acyclic, each nonisolated \(v\) consequently has a retained neighbor \(u\) with \(\deg_G(v)+\deg_G(u)\le n+1\).

If all retained degrees are at least \((1/2+\delta)n\), write \(\eta=2\delta-1/n>0\). The auxiliary digraph at **every** root has minimum indegree at least \(\eta n\). For \(m\) independent samples from \(R\) with replacement the probability that some sampled vertex has no sampled in-neighbor is at most \(m(1-\eta)^{m-1}\), by conditioning on that sample and using \(|R|\le n\). When this bound is below one, some sampled set contains a directed cycle of length at most \(m\). It yields an alternating cycle of length at most \(2m\) on at most \(m\) axes through the first and second distance layers of the root. For any fixed positive \(\delta\), one may take \(m\) independent of all sufficiently large \(n\). The minimum-degree condition is stronger than a positive excess in average edge density.

## Exact replay

Run `python3 pole_tournaments.py` and compare stdout with *pole_tournaments.json*. The replay enumerates cube orientations in dimensions one through three, evaluates positive and zero directional weights, and checks the pole and facet inequalities. In odd dimensions it additionally constructs the parenthesis extremizers and enumerates the actual cyclic three-faces by topological sorting. It tests the dominant-axis construction and the quantitative facet bounds in higher dimensions.
