# Two complete concentric regular polygons of arbitrary orders

**Theorem.** The union of two complete concentric regular polygons with no three collinear vertices has at least \(\lfloor N/2\rfloor\) distinct positive distances, where \(N\) is its number of distinct vertices. The radii, phases and orders are arbitrary. The argument below covers \(N\ge16\). The same conclusion below 16 follows from the known small-cardinality bounds cited in the separate 16–17 manuscript.

If both radii agree, a circle centered at any vertex meets the common circumcircle in at most two vertices, giving \(\lceil(N-1)/2\rceil=\lfloor N/2\rfloor\) distances. Otherwise normalize the radii to \(1,r\) with \(0<r<1\). Write \(a\le b\) for the orders, independent of the assignment of radii, and \(L=\mathrm{lcm}(a,b)\). Then \(N=a+b\). The cross distances have squares \(1+r^2-2r\cos(\phi+2\pi j/L)\) with all \(L\) residues attained. A repeated cosine forces \(L\phi/\pi\in\mathbb Z\), since two different arguments sum to zero modulo \(2\pi\). Without repetition the cross distances already suffice. In all cases there are at least \(\lceil L/2\rceil\) distinct cross distances. If \(a\nmid b\), then \(L\ge2b\ge a+b\). It remains to consider \(a\mid b\) and \(\phi\in(\pi/L)\mathbb Z\).

Write \(A,B,C\) for the positive squared distance palettes internal to the outer polygon, internal to the inner polygon, and between the two. Their values have the form \(u-v(X+X^{-1})\) at roots of unity \(X\), with the respective pairs
\[
 (u,v)=(2,1),\quad(2r^2,r^2),\quad(1+r^2,r).
\]
The three constants \(u\) are pairwise distinct. The Laurent polynomial comparing any two of these forms is \(c-v(X+X^{-1})+w(Y+Y^{-1})\), where \(c,v,w\ne0\). Its Newton polygon is the diamond of area 2. It contains no one-dimensional torus coset. Indeed, substituting \(X=\alpha z^p,\ Y=\beta z^q\), with \(p,q\) integers not both zero, leaves the nonzero constant unmatched if \(pq\ne0\). If \(pq=0\), the terms with exponents \(\pm p\) or \(\pm q\) from the nonconstant variable remain unmatched. Beukers and Smyth's main theorem therefore bounds all root-of-unity pairs on the curve by \(22\cdot2=44\). [Beukers and Smyth, *Cyclotomic points on curves*, Section 4.1](https://www.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf)

Each common palette member ordinarily supplies four torsion pairs, by independent inversion of \(X,Y\). A variable supplies just one value at \(X=\pm1\) or \(Y=\pm1\). Such an endpoint loses at most two out of the four pairs, counting losses additively even if both are endpoints. Each internal palette has only one possible endpoint among its positive lengths, since its other endpoint corresponds to the excluded zero. The cross palette has two endpoints. Thus there are at most three endpoint incidences in any of the three pairwise comparisons. If there are \(I\) common lengths the total number of pairs is at least \(4I-6\), so \(I\le12\).

If \(a<b\), divisibility gives \(a\le b/2\). The larger polygon's internal chords and the cross chords give at least
\[
 \lfloor b/2\rfloor+\lceil b/2\rceil-12=b-12\ge (a+b)/2
\]
for \(b\ge48\). If \(a=b\), the three palettes together have at least
\[
 2\lfloor b/2\rfloor+\lceil b/2\rceil-36=b+\lfloor b/2\rfloor-36
\]
members, sufficient for every \(b\ge72\).

The frozen interval proof in the dihedral folder covers all orders 3 through 64 with total at least 16. It tests all remaining possible ratios forced by one shared internal chord or, when two odd orders have disjoint internal palettes, a shared shortest cross chord. The ratio list follows by solving one linear or quadratic equation in \(r\); disjoint outward-rounded intervals certify the lower bounds. The only uncovered cases in the argument above were equal orders 65 through 71. The same exact interval construction is applied to these seven in ring_gap.py. The least certified numbers over their surviving finite ratio tests, in order, are 96, 94, 99, 101, 100, 103 and 105. All exceed their respective targets. The at-most-64 records and their derivation are in ../dihedral/geometry.md, ../dihedral/two_rings.py, ../dihedral/two_rings_64.json and ../dihedral/receipts.txt. The seven-order extension is in ring_gap.json.

This is an all-orders theorem for the stated two complete polygons. It does not restrict every possible planar configuration to that form.
