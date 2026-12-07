# Incidence constraints on a maximal short

Assume the regular ternary host model and a short axis of weight twelve. In the quotient by that axis, consider the 72 projected nonpivot planes. Join two when their intersection is a projective line. This graph has at most 141 edges. If the other short axes have weights \(w_y\), then \(\sum_{y\ne z}w_y^2\le550\). Every nonpivot host has total short weight at most 23. These deductions apply to any location of a maximal short. [Quotient construction and local degrees](MAXIMAL-PIVOT-PROJECTION.md)

Each projected plane has four marked points with local degrees \(3w_y\) and nine other points of degree three. Its four tangents are the only possible shared lines. Write \(W_P\) for its sum of marked weights, \(k_P\) for its number of line-sharing neighbors, and \(d_P\) for its number of disjoint projected planes. The point-incidences with other planes number \(3W_P-4+18\). A line-sharing neighbor contributes four incidences and a neighbor meeting at one point contributes one. Thus
\[
 d_P = 3(19+k_P-W_P).
\]
The tangent geometry gives \(k_P\le4\), and \(k_P\le2\) if any shared tangent is triply occupied. In particular \(W_P\le23\), with equality possible only when all four tangents are shared once and no projected plane is disjoint from \(P\). A plane on a triply occupied tangent has \(W_P\le21\).

Let \(L\) and \(D\) count unordered line-sharing and disjoint pairs. A marked point \(y\) is present in \(3w_y\) projected planes, so summing the local identity gives
\[
 2D+9\sum_{y\ne z}w_y^2=4104+6L.
\]

## Structure near degree four

Call a vertex regular when it has graph degree four. Each of its four tangents lies in exactly one other projected plane. For an ordinary quotient point lying on a tangent of a quadrangle, at least one additional tangent passes through that point: the four marked points, counted on lines through it, give an even number of tangents.

Two adjacent regular vertices have identical closed neighborhoods. To see this, let regular planes \(P,Q\) meet in a line and let \(R\) be a further neighbor of \(P\). The two distinct shared tangents in \(P\) meet in an ordinary point \(a\). The three planes \(P,Q,R\) exhaust the planes through \(a\). A second tangent through \(a\) in the regular plane \(Q\) is shared, so its partner must be \(R\). Interchanging \(P,Q\) proves equality. Consequently a connected component consisting entirely of regular vertices is a complete graph on five vertices.

A regular plane \(P\) and any nonneighbor \(Q\) have at most one common neighbor. A common neighbor contains two intersecting lines, one from each plane, so their intersection is the unique point of \(P\cap Q\). Two common neighbors would give four incident planes at this point. This is impossible at an ordinary point. At a marked point both shared lines of \(P\) would be the unique tangent through that marked point, giving a triple-occupied tangent in a regular plane.

Partition the regular vertices outside their isolated five-vertex components into classes of adjacent regular vertices with the same closed neighborhood. A class is a clique of size \(s\), and its members have exactly \(5-s\) common defective neighbors. Since each defective vertex has degree at most three, \(s\le3\). Each class is thus specified by a subset \(S\) of two, three or four defective vertices and its size is \(5-|S|\). Two different classes have at most one defective neighbor in common by the preceding paragraph.

## Counting the exceptions

The total degree deficit is \(288-2L\). If it were at most four, at most four vertices would be defective. Label these vertices \(0,\dots,n-1\) for \(0\le n\le4\). Enumerate the possible classes by taking every family of the subsets \(S\) above with pairwise intersection at most one. Enumerate the edges among the defective vertices. The degree of a defective vertex is its internal degree plus \(\sum_{S\ni v}(5-|S|)\). Retain degrees of at most three and total deficit at most four. There are respectively 1, 1, 1, 3 and 11 labelled configurations before testing the total number of planes. In every one,
\[
 72-n-\sum_S(5-|S|)
\]
fails to be a multiple of five. The remaining regular planes would need to be partitioned into isolated five-vertex components. This excludes total deficit at most four. The deficit is even, so \(L\le141\). [Complete finite graph enumeration](audit-tangent-graph-deficit.py) · [Exact counts](tangent-graph-small-deficit.json)

The global weight-square identity now gives \(\sum w_y^2\le550\). Equality requires \(L=141\) and \(D=0\). If \(T\) tangent lines are each shared by three planes, their three-vertex components are disjoint and contribute at least six units of degree deficit per triple line. This also gives \(\sum w_y^2+2T\le552\). The Lean module checks the integer deductions from the incidence identities and degree constraints. The geometric argument and finite graph enumeration are supplied above. [Lean arithmetic](MaximalProjectionDegrees.lean) · [Fresh kernel audit](maximal-projection-degree-audit.log)
