# Polynomial inputs of degree at most two on the matched-square-pair family

**Hypothesis.** Let x=m²<y=n² be coprime positive integer squares, let w be rational with 0<w<1, and put Z=k². Define

    a=(wZ−y)/(xy),
    b=((1−w)Z−x)/(xy),
    c=(w(1−w)Z−wx−(1−w)y)/(xy).

Assume that at least one rational specialization k makes a,b,c positive integers. Then the only X∈Q[k] of degree at most two for which F(X)=(1+aX)(1+bX)(1+cX) is square in Q(k) are **0, x and y**. This is a function-field identity statement. Sporadic integral points, higher-degree sections and rational sections with denominators are outside its conclusion. The positive-integral-specialization hypothesis is essential for the triangle case below.

**Elementary identities.** At X=x one has 1+ax=wk²/y and 1+cx=w(1+bx); as y is a square this gives a square product. At X=y, 1+by=(1−w)k²/x and 1+cy=(1−w)(1+ay), likewise a square. F(0)=1. The coefficients are distinct affine functions aᵢ=AᵢZ+Bᵢ. They satisfy xy(a+b)+x+y=k². A rational k specializing to integral coefficients is thus integral and gcd(k,xy)=1. The latter follows by reducing the identity modulo each prime dividing x or y.

A polynomial square in Q(k) is the square of a polynomial in Q[k]. If G(Z)≠0 and G(k²) is a square, its square root changes under k↦−k by a sign. Hence G(Z) is either a square in Q[Z], or Z times a square there, according as deg_Z G is even or odd.

**Constant and linear marks.** For constant T≠0 the three factors are linear in Z. Their product must be Z times a square, so some factor vanishes at Z=0 and the other two have the same Z-root. The three reciprocals −1/Bᵢ are distinct and positive since B_c is strictly between B_a and B_b. The a- and b-intercepts give the two known marks x,y. At the c-intercept T=xy/[wx+(1−w)y], the other factors could share a root only at a=b, at Z=(y−x)/(2w−1) when 2w≠1. The condition 1+aT=0 there reduces to 2w(1−w)(y−x)=0 with a nonzero denominator; alternately multiply out before specializing. If w=1/2 the a and b lines are parallel and distinct. Thus there is no third constant mark. A nonconstant linear X in k gives a product of three degree-three factors and hence odd degree nine.

**Even quadratic mark.** Write X=UZ+V, U≠0. Each Pᵢ=1+(AᵢZ+Bᵢ)X is quadratic in Z, and their degree-six product must be an ordinary square in Q[Z]. A common root of two factors has X≠0 there and must be a crossing of the corresponding coefficient lines; consequently each pair shares at most one distinct root. If one quadratic has a double root, the other two can have the same odd roots only if they also have double roots. Otherwise all three are squarefree, each zero is shared with exactly one other polynomial, and the three pair crossings are distinct zeros of their respective pairs.

In the all-double case each discriminant condition is (AᵢV−UBᵢ)²=4AᵢU. All AᵢU are positive rational squares, so their ratios force w=r², 1−w=s² with r,s>0 rational. Since xy is a square, U=h² for nonzero rational h. Write P=n/r and Q=m/s. Dividing each signed discriminant equation by h gives a common V/h:

    −P²h+2εmP = −Q²h+2ηnQ = −(P²+Q²)h+2θPQ,

where each sign is ±1. Eliminating h gives P³(θQ−εm)=Q³(θP−ηn). Substituting P,Q and using 1−s²=r² converts this to y(1+ηθ r)=x(1+εθ s). The signed pair R=ηθr, S=εθs would lie on both R²+S²=1 and yR−xS=x−y. Then (xR+yS)²=x²+y²−(x−y)²=2xy, which cannot be a rational square because xy=(mn)².

In the squarefree triangle case, the a,c and b,c crossings occur at Z=(y−x)/w and Z=−(y−x)/(1−w), forcing X=y and X=x respectively. Their unique interpolating affine function is X=w(1−w)Z+x+w(y−x)=cxy+x+y. The third crossing a=b is unavailable at w=1/2. Else it occurs at Z=(y−x)/(2w−1). Multiplying 1+aX there by xy(2w−1)² gives −(y−x)w(w−1)((x+y)w−x). Thus w=x/(x+y) is necessary. In this case a=k²/[y(x+y)]−1/x. At an integral specialization, (ax+1)y(x+y)=xk², contradicting gcd(kx,y)=1 and y>1.

**Quadratic with a nonzero odd part.** Write X=Uk²+Vk+W with UV≠0. A pair of quartics 1+aᵢX can share a root only where aᵢ=aⱼ. Each such crossing lies at a fixed k²-value, giving at most two conjugate positions k=±k₀. Both cannot be shared because the shared requirement sets X to the same finite individual value and X(k₀)−X(−k₀)=2Vk₀≠0; all the finite crossing values of Z are nonzero. In particular b=c occurs at the strictly negative Z=−(y−x)/(1−w). Its two k-roots are conjugate over Q, so neither can be a common zero of the two rational quartics. If an odd root of one factor is shared, the total square condition requires exactly one other odd multiplicity there. This gives a simple graph with at most the edges ab, ac. Each vertex has even degree since its quartic has even degree. The only such subgraph is empty.

All three quartics are therefore constant times squares. Comparing coefficients in

    1+(Ak²+B)X = AU (k²+V k/(2U)+M)²

first uses the k³ coefficient as displayed. The k coefficient gives M=B/A and the k² coefficient then gives W=V²/(4U)+(B/A)U. This would force all three ratios Bᵢ/Aᵢ equal. The c ratio is the sum of the other two strictly negative ratios, a contradiction.
