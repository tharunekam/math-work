# Saturated mirrored heptagrams do not extend to eleven sites

All forty-one saturated seven-distance words of the diameter heptagram from `eleven-seven-low-shells.md` are ruled out. A normalized word gives the ranks on pairs 01,02,…,06,12,…,56 in lexicographic order. Rotate the mirror-fixed vertex to index 0. Circulating around the convex hull the remaining three mirror pairs have coordinates

    (x₂,b), (x₃,1), (x₁,a), (x₁,−a), (x₃,−1), (x₂,−b).

The fixed vertex is (0,0). Choose the horizontal axis along the reflection line, choosing its positive ray into the polygon. The diameter star has normalized edge length two. The symmetry and strict convexity give 0<x₂<x₃<x₁, 0<a,b<1. The first ordering follows from relative boundary order from the single fixed vertex to the opposite vertical hull edge. The strict height bounds follow because 16 and 34 are nondiameters. The three diameter equations give X=√(4−a²), Y=√(4−(a+b)²), Z=√(4−(1+b)²), with x₁=X, x₂=X−Y and x₃=X−Y+Z.

## Exact boxes and four possible observers

Partition the unit square for (a,b) into dyadic boxes. Bound all core squared distances and intersect the corresponding rank intervals according to the word. Their numeric order supplies further intersections. The implementation uses exact fixed-point lower and upper bounds on the grid of denominator 2²⁰. Products are checked for exact integer range, integer square-root endpoints are checked by squaring, and division endpoints by multiplying back.

Every outsider sees only the six nondiameter ranks. For three prescribed squared spokes u,v,w to vertices 0,2,5 its vertical coordinate is (w−v)/4 and its horizontal coordinate is (2u−v−w+2d)/4x₃ with d=x₃²+1. Check the norm at pin 0 and require each of the four remaining spokes to meet some allowed interval. Reflecting exchanges the two outer anchor labels and includes both signs when they differ. Every triple identifies at most one point for an actual metric. Build adjacency when two possible observers can have a permitted nondiameter distance. If no four form a clique, no eleven-site board extends the core. The calculation in `eleven-seven-saturated-mirror.cjs` through depth thirteen exhausts thirty-three words and leaves only the exact boxes in `eleven-seven-saturated-mirror.json` for the final eight. Large interval candidate sets are conservatively kept.

## Quadratic function fields on the boundary cases

Use dᵢⱼ for a squared core distance. The identities d₁₂=4−4b, d₁₃=4−4ab, d₁₆=4b², d₃₄=4a², d₂₃=(Y−Z)²+(1−a)² and d₂₄=d₂₃+4a simplify eight remaining words to four cases.

1. If d₁₂=d₂₃ and d₁₆=d₂₄, then a=b²+b−1. Over ℚ(b), adjoining W=XY is sufficient. Its square is X²Y². The first identity gives 2YZ=Y²+Z²+(1−a)²−(4−4b), and XZ follows from W·YZ/Y².
2. If d₂₃=d₃₄ and d₀₂=d₁₃, set V=Y−Z>0. Then V²=3a²+2a−1 and W=XV. From (X−V)²+1=4−4ab obtain b=(2W−X²−V²+3)/(4a). Next use (Y+Z)V=(1−a)(1+a+2b) to express XY, XZ and YZ in ℚ(a,W).
3. If d₀₁=d₁₂ and d₀₂=d₂₄, write U=X−Y, so U²=4−4b−b² and XU=2−2b+ab. Squaring yields (1−b)a²+b(1−b)a+2b²+2b−3=0. The quadratic formula places a in ℚ(b,W) with W²=b²(1−b)²−4(1−b)(2b²+2b−3). The second identity gives 2XZ=Y²+(1+a)²−1−U². Also XY=X²−XU and YZ=XY·XZ/X².
4. If d₀₂=d₁₆=d₃₄, then a=b and X+Z=Y+√(4a²−1). Squaring twice gives the univariate polynomial tested in `eleven-seven-saturated-finish.cjs` after the excluded endpoint factors are removed.

For the first three cases all seven squared distances and H=x₃² lie in the indicated quadratic field. For any anchor word u,v,w the necessary norm identity is

    (2u−v−w+2d)² + H(w−v)² − 16Hu = 0.

Take the quadratic norm to a polynomial in the real parameter. All divisions are exact or are by denominators known nonzero in the geometric chart. A nonzero norm may discard factors forcing a=0,1 or b=0,1. In the second case the other conjugate value of b is strictly negative whenever a,b are physical, since X²+V²−3=2a(a+1)>0. In the third case the other root for a is −b−a<0. Hence no conjugate zero of those endpoint factors can hide a physical value. The first case has rational a and b.

For a parameter box [l/q,r/q], the polynomial p has no zero there if the coefficients of (q(1+t))^deg(p) p((l+rt)/(q(1+t))) have a common weak sign and the endpoint coefficients are nonzero. This uses exact integers. Apply the test to individual anchor triples and repeat the four-observer clique check. All remaining boxes close, including the univariate fourth case. This is an ordinary exact certificate. The twelve six-color nonregular heptagram metrics allow one additional shared length and are a separate case.
