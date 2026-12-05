# Eight-point derivative fibers for a growing set of cubic power permutations

Let Q=2^m, K=GF(Q), L=GF(Q²), and choose an integer k with 2≤k≤m−3. Put j=min(k+1,m−k). Whenever

    m > 4j + 2,

the power with exponent d=1+2^k(Q+1) on L has differential uniformity at least eight. The conclusion holds regardless of whether this exponent is a unit. Among unit exponents it excludes the entire Frobenius orbit and the orbit of its compositional inverse from A401119. The bound allows k to grow with m on either side of the interval.

## The exact linear map on a relative-trace slice

Put η=2^k and let N(x)=x·x^Q, T=x+x^Q. The power is f(x)=x·N(x)^η. Its normalized derivative D(x)=f(x+1)+f(x) satisfies

    D(x)=N(x)^η+(x+1)(T+1)^η.

For h∈K, the trace of x+h is still T and N(x+h)=N(x)+Th+h². Therefore

    D(x+h)+D(x) = h^(2η) + T^η h^η + (T+1)^η h.

Every T∈K occurs: the map x↦x+x^Q from the quadratic extension has kernel K and hence image K. The map T↦T^η is bijective on K. Thus it suffices to find some w∈K for which the linearized polynomial h^(2η)+w h^η+(w+1)h has three binary-linearly independent roots.

## Obtaining a nondegenerate relation on three roots

Consider the matrix with rows (x,x^η,x^(2η)) for x=α,β,γ. Seek a point P=[α:β:γ]∈PG(2,K) where the determinant vanishes, the coordinates are independent over GF(2), and the first two columns are independent over K. The last property makes the coefficient on the highest original Frobenius power nonzero.

Use the triple I={0,k,k+1} when j=k+1. When j=m−k, apply the automorphism z↦z^(2^(m−k)) to every entry in the original matrix and reorder its columns. At K-points the resulting triple is I={0,1,m−k}. This operation preserves vanishing and column independence. In both choices I={0,i,j}, gcd(i,j)=1 and j>2.

The quotient of the Moore determinant for I by the usual determinant for {0,1,2} is an absolutely irreducible projective plane curve defined over GF(2), of degree ℓ=2^j+2^i−6. This is Theorem 3.1 and its degree formula in Bartoli and Zhou, *Asymptotics of Moore exponent sets*. Their three-column theorem applies in characteristic two. [Paper, section 3](https://arxiv.org/pdf/1907.11100) · [Published version](https://doi.org/10.1016/j.jcta.2020.105281)

Let U=2^j≥8. We have ℓ<3U/2. Hasse–Weil on the projective smooth normalization, together with the plane-curve genus bound, yields at least Q+1−(ℓ−1)(ℓ−2)√Q rational points. Since m≥4j+3, √Q≥2√2 U². Hence the number of points exceeds Q/5: indeed 9/(8√2)<4/5.

Remove preimages of the seven GF(2)-lines, which contain every projective point with dependent coordinates. Their pullbacks have at most 7ℓ geometric points by Bézout; the irreducible curve has degree at least four. Also remove preimages of points where the first two original columns are proportional. For a K-point this means that all nonzero coordinate ratios are fixed by z↦z^η, so the point is defined over GF(2^g) with g=gcd(k,m). In the direct choice g≤k≤j and in the translated choice g divides m−k=j. There are at most U²+U+1 such projective points. Each has at most ℓ preimages under normalization, as one sees by pulling back any line through the point that does not contain the curve. Altogether at most ℓ(U²+U+8) ≤ 3U³ points are removed. Since Q≥8U⁴ and U≥8, this is smaller than Q/5. A rational point P meeting all requirements remains.

The singular original matrix has a column relation (a,b,c) over K with c≠0. The polynomial aX+bX^η+cX^(2η) vanishes on the binary span of its three independent coordinates. Choose a nonzero root α in that span, substitute X=αY, and divide by cα^(2η). The resulting polynomial is Y^(2η)+wY^η+vY. It vanishes at 1, so v=w+1, and its kernel has at least eight elements. The trace-slice identity supplies the desired common derivative output on L.

For instance k=3 and m=19 satisfy m>18. This excludes d=1+8(2^19+1). The proof gives the same exclusion for every m≥19 along this fixed k and supplies a new family for every other k in the range. This is an ordinary proof using a published irreducibility theorem. It does not supply a kernel proof of the Moore-curve inputs or settle the remaining exponents.

On the reflected arm one can weaken m>4j+2 to m≥4j when j=m−k. The degree for indices {0,1,j} is ℓ=U−4. Put S=√Q≥U². The genus bound gives at least S[S−(U−5)(U−6)]+1≥U²(11U−30)+1 normalization points. This exceeds (U−4)(U²+U+8) for every U≥8. The excluded dependence lines and degenerate-column points together have at most ℓ(U²+U+8) rational preimages by the same intersection bound, so a suitable point still remains.

## Cubic exponents in larger fields

The same result yields obstructions for a cubic exponent D=2^a+2^b+2^c in GF(2^n), even when c−b is not half the field degree. Choose distinct b,c and write g=gcd(|c−b|,n). Suppose n/g is even and take k≡b−a mod g in [0,g). On the subfield GF(2^(2g)), the two indices b,c differ by g modulo 2g because (c−b)/g is odd. A Frobenius rotation puts the a-th index at zero. The remaining two indices are k and k+g in some order. Hence the exponent restricts, up to rotation, to 1+2^k(2^g+1). When 2≤k≤g−3 and g>4 min(k+1,g−k)+2, its eight-input certificate lifts unchanged to the original field. The same restriction argument applies to any integer exponent, of any binary weight, that reduces to this family modulo 2^(2g)−1.
