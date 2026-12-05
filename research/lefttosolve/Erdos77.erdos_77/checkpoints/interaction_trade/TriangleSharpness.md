# One interaction is necessary on a four-vertex triangle-replacement interface

Take old endpoints \(a,b\), new endpoints \(x,y\), and no retained vertices. Fix \(ab\) red and \(xy\) blue. A monochromatic triangle would use one of these two fixed edges. For each new endpoint, at least one of its two edges to the old endpoints must be blue. For each old endpoint, at least one of its two edges to the new endpoints must be red.

Encode the blue crossing edges as a subset of the two-by-two grid. The two red forbidden rectangles are the columns, each of which this subset must hit. The two blue forbidden rectangles are the rows, neither of which it may contain. All four clauses are inclusion-minimal. Each pair belongs to a clause of each color, so pure-variable peeling removes nothing.

This is an actual replacement restriction from maximum-order \((3,3)\)-avoiders. Take two copies of the five-cycle, color cycle edges red and the other edges blue, and retain no vertices. In the first copy select the edge \(01\). In the second select the nonedge \(02\). The five-cycle and its complement are both five-cycles, and the six-vertex triangle bound establishes maximal order. The selected old and new endpoints carry exactly the two fixed edges above. Painting \(ax,by\) blue and \(ay,bx\) red completes the interface. The red graph is the path \(y,a,b,x\) and the blue graph is the path \(a,x,y,b\). Both avoid triangles.

The same obstruction occurs at full five-vertex order with one retained vertex. In a single red five-cycle take the retained vertex \(r=0\), old endpoints \((a,b)=(2,3)\), and new endpoints \((x,y)=(4,1)\). The old edge is red, the new edge is blue, both edges from \(r\) to old endpoints are blue, and both from \(r\) to new endpoints are red. Every mixed triangle through \(r\) already has two fixed edges of different colors. The four interface clauses above are therefore the full raw system and its peeled core. Its diagonal matching in blue reconstructs the original five-cycle. Equivalently one can take two copies of the same cycle, identify their retained vertices, and select these endpoints in their respective copies. Thus the worst-case number of signed interactions at fixed retained size is exactly one for \(s=0\) or \(s=1\); for \(s\ge2\) the small-side bound makes it zero whenever such an instance exists.

## Why positive endpoint-additive costs fail

Write \(w_{ij}=u_i+v_j\) with positive offsets. Choose an old row \(i_*\) minimizing \(u_i\). In each column, its pair is cheapest. The two pairs in this entire row form a minimum-cost column hitter, because every column hitter pays for at least one pair in each column. This hitter contains a forbidden row. A tie between the two row offsets still supplies a bad minimum. In the reverse orientation the two rows must be hit and the columns must be avoided. Choosing the least-offset column supplies the bad minimum. Thus every positive endpoint-additive profile has a bad global minimum in each orientation.

## One common positive profile isolates a good matching

Take \(u=(5,1)\), \(v=(1,5)\), \(f=(1,3)\), and \(g=(3,1)\). The costs \(u_i+v_j+f_i g_j\) are

\[
\begin{pmatrix}9&11\\11&9\end{pmatrix}.
\]

The diagonal meets both rows and both columns, contains no whole row and no whole column, and costs 18. In each orientation every hitter contains at least two pairs. A different two-pair hitter contains an off-diagonal pair and costs at least 20. A larger hitter costs at least 27. The same positive profile therefore makes the diagonal uniquely cheapest in either orientation. Together with the general one-interaction upper bound for fully satisfiable triangle replacements, this gives the exact worst-case interaction count of one under the convention that every global minimum must avoid the opposite clauses. It does not assert that all additive minima are bad. With equal offsets the diagonal and an entire row can tie.

`TriangleSharpness.lean` gives the real-cost bad-minimum proof, the exact integer profile, unique minimum over all selections in both orientations, a full four-vertex paint, and an avoiding five-cycle supplying the selected fixed edges. The raw-clause reconstruction follows directly from the four triples on these endpoints.

## A common profile can fail even with one old endpoint

Take one old vertex \(o\), no retained vertices, and four new vertices labeled \(1,2,3,4\). Their fixed red graph is the path \(3,1,2,4\). Its complement is the blue path \(1,4,3,2\). The interface has one pair per new vertex. To prevent a red triangle through \(o\), the set of crossing pairs painted blue must be a vertex cover of the red path. To prevent a blue triangle it must contain no edge of the blue path.

| Designated path | Good minimal cover | Bad minimal covers |
|---|---|---|
| Red | \(\{1,2\}\) | \(\{1,4\},\{2,3\}\) |
| Blue | \(\{3,4\}\) | \(\{2,4\},\{1,3\}\) |

These lists follow by covering the middle edge of each path and then its two outer edges. All clauses have size two, and every variable occurs in both colors, so peeling and inclusion-minimalization retain the system. A satisfying full paint is provided by the red five-cycle \(o,3,1,2,4,o\); its other edges are blue. The two fixed blocks can again be taken from two copies of that maximum-order avoider.

Let arbitrary positive pair costs be \(a,b,c,d\) in the column order above. All minima in the red orientation can be good only if \(a+b<a+d\) and \(a+b<b+c\), hence \(b<d\) and \(a<c\). The blue orientation similarly requires \(c+d<b+d\) and \(c+d<a+c\), hence \(c<b\) and \(d<a\). Together these strict inequalities give \(a<c<b<d<a\). No common pair-cost profile can therefore make every minimum good in both orientations, regardless of how many interactions are used to express it. Each orientation separately admits a positive endpoint-additive isolating profile, since this interface has one row. This example explains why the general upper bound lets the profile depend on orientation.
