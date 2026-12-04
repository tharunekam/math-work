# Boundary cancellation sharpens the progression-width bound

Let A and B each consist of n distinct points of the plane. Assume that all their squared cross distances lie in d+M{0,1,…,L}, where d is real, M>0 and L≥1 is an integer. Then n≤πL/2+O(√L), with an absolute implied constant. Opposite checkerboard colors of an integer disk attain the leading constant.

## Integer samples from a convex quadratic

For H≥0 integer and a quadratic q(t)=at²+bt+c with a>0, let s count any selected indices in {0,…,H} at which q takes integer values in [0,L]. Then s≤H/2+C√L for an absolute C, independent of the coefficients. Partition the H+1 indices into consecutive blocks of six. If each contains at most two selected indices, s≤2ceil((H+1)/6)≤H/3+2. Otherwise some i<j<k with k−i≤5 are selected. The leading coefficient is the second divided difference

a = ((j−i)(q(k)−q(j))−(k−j)(q(j)−q(i))) / ((j−i)(k−j)(k−i)).

The numerator is a positive integer, so a≥1/125. On each monotone half of the parabola the inverse image of [0,L] has length at most √(L/a). Indeed, after completing the square this follows from √(u+v)−√u≤√v, also when the vertex itself belongs to [0,L]. Such a set contains at most 2+2√(125L) integer indices in total. This proves the row bound.

## Planar lattice count

For both colors noncollinear set P=conv A, Q=conv B, and let c_A,c_B be the covolumes of their difference lattices. The companion planar proof gives x=area(P)/c_A, y=area(Q)/c_B with

xy≤(πL/2)²,   x,y≥(n−2)/2.

For completeness, the four-point distance identity yields dot products in (M/2)ℤ of magnitude ≤LM. Two independent opposite differences enforce discreteness of each full-rank difference group, and the mixed pairing determinant gives c_A c_B≥(M/2)². The convex difference bodies satisfy Q−Q⊂LM(P−P)°. The planar centrally symmetric polar area bound |C||C°|≤π² together with |P−P|≥4|P| and |Q−Q|≥4|Q| gives the displayed product. Triangulating each selected set proves the lower bounds. Hence for n≥L and L sufficiently large, x,y=O(L); for n<L the stated bound is immediate.

Choose affine integer coordinates in A's difference lattice. Let h be the minimum lattice width of P. One has h≤√(32x): choose a maximum triangle with edge vectors U,V and determinant T≤2x. Then P sits in a translate of [−1,1]U+[−1,1]V. The polar difference body contains the dual box |f·U|,|f·V|≤1/4 of area 1/(4T). Planar Minkowski supplies a nonzero integer f after dilation by 4√T, and compactness handles equality. A primitive minimizing linear functional is a vertical coordinate of a unimodular lattice coordinate system.

Let H₁,H₂ denote the integer edge lengths of the bottom and top horizontal edges, omitting an edge entirely when that face is a point. Let s₁,s₂ count the selected points on these closed edges. Their coordinates in order are integers from 0 through Hᵢ. Against any single pin of B, the normalized squared distance along this row is a genuine quadratic with positive leading coefficient: the point at index t in the physical Euclidean plane is p+t v for a nonzero real vector v, so the coefficient is |v|²/M. It takes integer values in [0,L] at the selected indices. The row bound gives sᵢ−Hᵢ/2=O(√L) as an upper bound.

Let G be the sum of primitive lattice lengths of the nonhorizontal edges. Since gcd(|Δx|,|Δy|)≤|Δy| on each such edge, G≤2h. There are at most G+2 remaining boundary lattice points after the closed horizontal edges are removed. For example, deleting those edges leaves at most two nonhorizontal polygonal chains; each closed chain of total edge length g contains at most g+1 points. If there are no horizontal edges, the entire closed boundary has G points. Let I be the number of all interior lattice points. Pick's equality gives I=x−(G+ΣHᵢ)/2+1. Consequently

n ≤ I+(G+2)+Σsᵢ ≤ x+3+G/2+Σ(sᵢ−Hᵢ/2) ≤ x+O(√L).

Here h=O(√x)=O(√L). The same bound holds with y. Thus n−O(√L)≤min(x,y)≤√(xy)≤πL/2.

If A is collinear and two points of B have distinct projected coordinates along that line, t=(|a−b₁|²−|a−b₂|²)/M ranges through distinct integers in [−L,L] and is an affine nonconstant parameter on the line. The normalized pinned squared distance is a positive-leading-coefficient quadratic in t. Translating t by L and applying the row bound with H=2L gives n≤L+O(√L). Otherwise B lies on a perpendicular line, and with the intersection as origin the squared cross distances are independent sums x²+y². The ordered-real sumset bound gives ≥2ceil(n/2)−1 values, whence n≤L+2. The symmetric argument covers either collinear color and singletons are immediate.

Lastly take A,B from the opposite parity classes in an integer disk of radius R, trimming the larger color. Then n=πR²/2+O(R), and all cross squared distances equal 1 modulo 4 and lie between 1 and 4R². Taking L=floor((4R²−1)/4) yields n/L→π/2. This estimates progression width rather than the number of actually realized values.
