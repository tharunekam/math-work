# Any rank-preserving realization requires a finite field of at least 149 elements

Consider a rank-preserving realization of a finite balanced three-dimensional Lobachevsky space in projective geometry over a finite field of order q. Its four-point hull-generating set locates the realization in PG(3,q). The bound holds for every choice of line size, plane size and number of points.

Let k be the number of points on a source line, m the number on a source plane, s the number of lines through a point within one source plane, t the number of source planes through a source line, r the number of source lines through a point, and v the number of source points. Partitions by the lines through a point and by the planes through a line give

- m=1+s(k−1),
- v=k+t(m−k),
- r=1+t(s−1).

Projecting from a represented point gives a finite 2-(r,s,1) design in a projective plane. There are t blocks through each of its points. A point outside a block containing s points has a distinct join to each of those points. Thus t≥s. ProjectiveResidues.md excludes equality by descent to a subgeometry and an external-line count. The Lobachevsky condition gives s≥k+2, with k≥3. The ambient through-line pencil contains q+1 planes, so t≤q+1. In the three-point-line case, m=13 and m=15 are impossible in a field representation by the local incidence classifications discussed in FieldDescent.md.

Two independent incidence counts require m·s/k and v·r/k to be integers, for the number of lines inside a plane and in the whole space. The number of planes through a point is p=r·t/s. The number of planes in the space is H=v·p/m, so p and H must also be integers.

The represented m-point plane, and the projected design on r directions, are point subsets of PG(2,q). For any such finite n-point design with b represented secants and u secants passing through each point, the number of ambient lines with no source point is q²+q+1−b−n(q+1−u). This must be nonnegative for (n,b,u)=(m,ms/k,s) and (r,rt/s,t).

Write T=(vr/k)(q+1−t). This counts ambient planes meeting the point set in exactly one complete source line. Each other ambient plane contains either an entire source plane, a single point, or no points. Set I=v(q²+q+1), the total number of incidences between represented points and ambient planes. Nonnegativity of the number of one-point and empty ambient planes gives

- mH+kT≤I,
- I≤(q+1)(q²+1)+(m−1)H+(k−1)T.

For q≤143 we have k,s,t≤144. Applying these necessary divisibilities and inequalities across this finite box leaves precisely the candidates below. The last column gives the order range surviving these first counts.

| v | k | m | Size r of projection from a point | Secant size s in that projection | q |
| --- | --- | --- | --- | --- | --- |
| 307 | 3 | 19 | 153 | 9 | 134–143 |
| 273 | 3 | 21 | 136 | 10 | 121–143 |
| 681 | 6 | 51 | 136 | 10 | 121–123 |

Projective19Bound.md gives the tangent-moment contradiction for the first row. The other two have the same projected parameters. With 136 points and ten points per secant, every point of the projection belongs to fifteen secants and d=q+1−15 tangents. An external point X belongs to i(X) tangents, where i(X)≡136≡6 mod 10 and i(X)+(136−i(X))/10≤q+1. For q≤125 these restrict i(X)≤116. The number of external points is E=q²+q+1−136. Counting tangents and ordered pairs of distinct tangencies gives Σi=136dq and Σi²=136·135·d²+Σi. Since 116 and 126 are consecutive allowable residue values, (i−116)(i−126)≥0 at each external point. The first moment violates Σi≤116E at q=121 through 125. The second violates 242Σi≤Σi²+116·126E at every q from 126 through 143.

Therefore no integer order q≤143 is possible. Since 144,145,146,147,148 each have at least two distinct prime factors, the least remaining finite-field order is 149. The bound leaves the abstract existence problem open.

SmallProjectiveOrders.lean encodes the integer filters and the tangent test for the 136-point residue. Projective19Count.lean and Projective19Tangents.lean encode the independent 153-point test. The Python program scan_small_projective.py independently reproduces every column and checks the tangent moments. The coordinate descent, classical incidence theorems and connection between the geometric definitions and arithmetic are mathematical arguments requiring the hypotheses above.

## Replaying the numerical certificates

With Lean 4.33.1 on the path, place SmallProjectiveOrders.lean, SmallProjectiveChecks.lean and verify_small_projective.py in one directory. Run the command below. An explicit path to the 4.33.1 binary may be supplied with the optional flag --lean.

```sh
python3 verify_small_projective.py --out cutoff-receipt
```

The script checks the Lean Git revision, compiles the definitions into an isolated output directory, checks the disjoint bounded slices, verifies the complete declaration list, and writes raw output, source digests, command lines and an axiom report. The numerical files import only the Lean standard library. Python uses only its standard library.

For the finite search, s and t are integers between 0 and 144 inclusive. The necessary plane line-count integrality m·s/k gives k dividing s(s−1) because m=1+s(k−1). The necessary point plane-count integrality rt/s gives s dividing t(t−1) because r=1+t(s−1). Hence the verifier may enumerate exactly the larger successors d<j≤144 satisfying d dividing j(j−1). Independent checks establish every entry of those tables. The actual parameter checks require k≥3, s≥k+2, t>s; reject k=3 with m=13 or m=15; enforce the four integer incidence counts; and verify the ambient inequalities in every integer order from 0 through 143. Every set of hypotheses imposed on this finite box is justified in the geometric argument above. The fixed 153-direction projection certificate is independently available in Projective19Tangents.lean. Its numerical theorem no_medium_tangents covers exactly q=134 through 143.

For memory-constrained hosts, append --checks-per-process 16 to the same command. This runs 36 scopes independently, keeping the text of every theorem declaration and its proof exactly as supplied in SmallProjectiveChecks.lean. The default attempts the original module in one process. In either mode, the verifier requires the same complete 569-name axiom report.
