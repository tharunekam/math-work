# A regular 24-vertex endpoint example and a sparse-half theorem for its twelve-slot class

Let \(H\) be maximal triangle-free, with minimum degree at least \(n/3\). Suppose that twelve landmark slots witness failure of \(\mathcal D_4\) and that their slot graph is the sixth class (zero-based) in the [endpoint census](Tight-six-cycle-obstruction.md). Then \(H\), and every spanning subgraph of \(H\), has a set of \(\lfloor n/2\rfloor\) vertices spanning at most \(745/39744<3/160\) times \(n^2\) edges. The weighting theorem holds for real capacities on every feasible support. A 24-vertex regular four-chromatic example proves this class can occur with \(\mathcal D_3\) intact.

## From the twelve slots to a finite graph of types

We label the slots \(0,\ldots,11\). In order, their neighbourhood masks in the slot graph are
~~~text
30 225 1793 2337 1601 1546 2322 2818 204 180 2100 1224
~~~
Bits are numbered from the least significant bit. Since each physical vertex sees at most four slots and the sum of their twelve degrees is at least \(4n\), every physical vertex sees exactly four of them, and every slot vertex has degree exactly \(n/3\). These four incidences form an independent set in the slot graph. The twenty allowed masks form a graph \(T\) in which two masks are adjacent precisely when disjoint. Testing its triples shows that \(T\) is triangle-free. Moreover, every one of the twelve displayed masks is occupied by its own physical landmark. They are distinct in this class. If two physical vertices have disjoint types and are nonadjacent, maximality gives a common neighbour. Its type would form a triangle in \(T\). Thus \(H\) is exactly the complete blow-up induced by its occupied types, and adding edges during saturation is harmless for the asserted upper bound.

Write \(w_t\) for their normalized masses, \(B_{it}=1[i\in t]\), and \(A_{st}=1[s\cap t=\varnothing]\). We have \(Bw=\mathbf1/3\), \(w\ge0\), and \((Aw)_t\ge1/3\) for occupied \(t\). The incidence equations imply \(\sum w_t=1\) since each column sums to four.

## The entire feasible set

The marginal polytope \(Bw=\mathbf1/3,\;w\ge0\) has 44 vertices. The checker selects all 125,970 twelve-column bases and finds 43,070 nonsingular matrices. It uses fraction-free integer elimination and back substitution, then removes negative and repeated solutions. Full row rank and the standard basic-feasible-solution characterization make this enumeration exhaustive. The denominator classes \(6,9,12,15\) have respective counts \(10,16,10,8\).

There are eight optional types in increasing numeric order and \(2^8\) possible supports after including the twelve landmarks. For a proposed set \(U\), the face supported in \(U\) is the convex hull of the original vertices supported in \(U\). In 112 of the 189 masks outside the six candidate maximal supports \(57,85,108,147,170,198\), this face is empty or excludes at least one required positive coordinate. For each of the other 77, the certificate gives nonnegative \(p,q\) with \(\sum p=1\) and
\[
       p\cdot w+q\cdot(A_Uw-\mathbf1/3)\le0
\]
on every vertex of the face. At a feasible point of exact support \(U\) its first term is positive and its second nonnegative. Thus these 77 supports are excluded as well.

The remaining 67 supports are clipped by the degree inequalities of their optional occupied types. For an obligatory landmark row the degree is already \(1/3\). After a halfspace cut the surviving vertices and the hyperplane crossings of the original edges give exactly the new vertices. For two vertices \(u,v\), restrict to their union of positive coordinates and the marginal equations together with the preceding cuts tight at both. Their minimal common face is an edge exactly when the number of restricted columns minus this matrix rank is one. The midpoint of \(u,v\) is in the relative interior of that face, which justifies the rank test even when the polytope is degenerate. A positive point on the requested support exists exactly when the surviving vertices collectively use every requested coordinate. Their barycentre then supplies it. This gives exactly **23** positive supports, each with two, three, or four corners.

## Physical halves over the whole polytope

An order of the types gives a feasible half at each corner by taking mass in that order until the selected mass is \(1/2\). For \(w=\sum \lambda_c w_c\), use \(x(w)=\sum\lambda_c x_c\). This is a genuine coordinatewise subweight of mass \(1/2\), and its cost is \(\sum_{c,d}\lambda_c\lambda_d x_c^\mathsf{T}A x_d/2\). Each leaf supplies a positive integer mixture of orders. If all mixed coefficients averaged over that mixture are at most \(K\), some physical half at every point of the leaf has cost at most \(K\).

The coefficient simplex may be subdivided across the midpoint of the edge joining two of its generators. Replacing one endpoint or the other covers the entire original simplex, by comparing the coefficients of those two endpoints. The argument holds even for affinely dependent physical corners. The supplied trees have 419 leaves, 4,020 distinct corner-pair tests counted across them, and 797 positively weighted orders counted with their leaf occurrences. The exact maximum mixed coefficient is \(745/39744<3/160\). All calculations in the replayer use integers and rational numbers. To lift to a finite graph, transfer mass between fractional graph vertices until at most one remains. With fixed sum their edge cost is concave along the transfer interval, so one endpoint has no greater cost. Round down the last coordinate when \(n\) is odd.

## A regular four-chromatic example at the exact threshold

Take the following occupied types and respective fibre sizes.
~~~text
type    30  156  180  204  225  1217  1224  1546  1601  1793  1794  2100  2322  2337  2352  2818
size     2    1    1    2    2     1     1     2     2     1     1     2     1     2     1     2
~~~
The complete disjointness blow-up has exactly 24 vertices, all of degree eight. It is triangle-free and maximal, since each pair of nonadjacent types has a common neighbour and each type has neighbours. Its independence number is eight. The quotient has 423 independent subsets. No union of three covers it, while the four independent masks \(30,1,63488,2016\) partition it. These latter masks index the sixteen **types in the displayed order**. Its minimum number of edges on twelve vertices is exactly nine, attained by taking all fibres in type-index mask 1018. For the lower bound one need only enumerate a set of full fibres and at most one partial fibre, by the same two-coordinate transfer argument. With integer total mass a partial fibre here has size one.

The graph satisfies \(\mathcal D_3\). For six slots with repetitions, testing the \(\binom{21}{6}=54,264\) multisets of types always finds a type seeing at least three slots. For \(m=1,3\), a failed \(3m\)-slot sequence forces every slot to see exactly \(m\) slots by the same degree-incidence equality. Its loopless undirected slot graph would be \(m\)-regular on \(3m\) vertices, violating the handshake identity for odd \(m\). By contrast, choose one landmark from each displayed landmark type for the twelve-slot sequence. Every vertex sees exactly four and \(\mathcal D_4\) fails. The example therefore gives a separation at minimum degree exactly \(n/3\). The existing Clebsch separation in the [TruReTuring record](https://www.trureturing.org/research/luczak-polcyn-reiher-conjecture-5-3/) concerns a different host.

## Reproduction

Run this from the directory containing the packet with Python 3.10 or later and a C++17 compiler named g++.
~~~sh
python3 verify_landmark_six.py
~~~
The script reconstructs the 44 distinct feasible basic points, certifies all 256 support decisions, regenerates the 23 polytopes, checks every physical mixture on its full simplex and independently checks every assertion about the 24-vertex example. The frozen inputs comprise the ordered marginal corners, the positive-support exclusions and the physical order trees. The clipped-corner file is checked by equality against the reconstruction.