# Acyclic padding of the 113-edge six-cube

In a cube parity orientation, retained edges point from even to odd vertices and missing edges point from odd to even. Start with a square-free graph whose parity orientation is acyclic. Put the graph in both parallel facets of the next cube, and retain a new rung over precisely the old even vertices. The horizontal orientations in the facets are the old orientation and its reverse. Every rung points from the first facet to the second. This makes the full orientation acyclic. Each mixed square has one retained rung and each horizontal square lies in a copy of the seed, so the new graph remains square-free. If the old graph has \(e_n\) edges, the new one has \(e_{n+1}=2e_n+2^{n-1}\).

The six-cube seed has edge mask
\[
 \mathtt{6b9e96699ca7d77f69b696695997a4fb69b69669dee96c9b}.
\]
Axes and their bit-zero endpoints are in increasing order. Its directional counts are \(20,17,19,17,22,18\), totaling 113. In every \(n\ge6\) this gives an actual acyclic square-free graph with
\[
 (n+1)2^{n-2}+2^{n-6}\quad\text{edges and density}\quad
 \frac12+\frac{17}{32n}.
\]

## Exact maximum in a prescribed two-facet family

Place this seed in each of the two six-dimensional facets of \(Q_7\), permitting every signed coordinate permutation of the upper copy. Among acyclic square-free completions, exactly **32 rungs** is optimal for every placement. Thus the seven-cube maximum **with these two prescribed facets** is 258. The padding construction supplies equality.

Here is the computer-assisted upper certificate. Denote the two six-cube orientations in their original parity conventions by \(O_0,O_1\); the actual upper orientation in \(Q_7\) is the reverse of \(O_1\). Let \(B\) be the sites whose rungs point from upper to lower. The number of retained rungs is
\[
                     32+|B\cap\mathrm{odd}|-|B\cap\mathrm{even}|.
\]
Use two implications forced on \(B\).

* If \(b\in B\), then every \(f\) reachable from \(b\) in **both** \(O_0\) and \(O_1\) belongs to \(B\). A forward rung at another such \(f\) closes a directed cycle with the lower path \(b\to f\), the upper return path \(f\to b\), and the backward rung at \(b\).
* If odd \(b\in B\), then every even neighbor \(e\) whose edge to \(b\) is retained in both seed copies belongs to \(B\). Otherwise both rungs and both horizontal edges would be retained.

In particular any adjacent even site with matching orientation in both original copies is forced by an odd \(b\in B\). For a shared missing edge this follows by the first implication, and for a shared retained edge by the second. Build a bipartite graph from odd sites to even sites that they force. A perfect matching proves \(|B\cap\mathrm{odd}|\le|B\cap\mathrm{even}|\) by restricting that matching to the odd members of \(B\).

The first matching test uses just the agreeing adjacent pairs. It succeeds on 25,672 of the 46,080 translations and coordinate permutations. The two full implications yield perfect matchings on another 13,234 placements. Their transitive closure gives perfect matchings on the final 7,174 cases. The only inference from a matching is an upper bound, so exactness also uses the explicit 32-rung graph.

The standalone replay *acyclic_113_facet_pairs.js* checks the seed's square constraints, directional counts and topological ordering from the mask. It independently constructs the actual reachability relations and maximum matchings at every placement. Run `node acyclic_113_facet_pairs.js` and compare stdout with *acyclic_113_facet_pairs.json*.
