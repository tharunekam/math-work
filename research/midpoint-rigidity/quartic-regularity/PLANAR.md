# Dimension two from maximal minors of the quartic symbol

This gives a short algebraic proof of the planar differential rigidity theorem already proved by JD Jones. The starting equation, its physical derivative ordering and the prior theorem are documented in [PlanarMidpoint](https://github.com/JD-Jones-ASES/PlanarMidpoint). The integer combinations and differentiated-minor argument here were independently computed.

Write the four cubic coordinates as $(a,b,c,d)=(C_{111},C_{112},C_{122},C_{222})$. Group the eight derivative coordinates by spatial direction, with the same four cubic components within each group. Collect the five degree-four monomials in each of two output coordinates of $P_C(J)$. This yields a $10\times8$ matrix $M(C)$ linear in $C$. The [standalone verifier](verify_planar.py) derives this matrix by expanding the three defining tensor contractions. Rows are numbered from zero; within each output coordinate, they start at $h_1^4$ and end at $h_2^4$.

**Planar rigidity.** Suppose the field is continuously differentiable on a connected open subset of the Euclidean plane and satisfies the quartic equation at every point. Then it is constant.

If the field reaches a value where $M$ has full column rank, openness of full rank and the clopen fiber argument in the [general criterion](README.md) give the result. Otherwise every eight-row minor of $M(C)$ vanishes throughout the domain. The derivatives of these minors vanish in both spatial directions. The zero field is constant, so choose a point with $C\ne0$.

The trace vector in an orthonormal frame is $(a+c,b+d)$. On the trace-free slice $(a,b,-a,-b)$ the determinant of the first eight rows of $M$ is

$$
10368(a^2+b^2)^3(21a^2+5b^2).
$$

It is nonzero for every nonzero real trace-free tensor. Therefore the chosen singular value has nonzero trace. Apply a fixed orthogonal change of basis and a nonzero constant scalar to put its trace equal to $(1,0)$. Orthogonal transformations preserve the obstruction by its tensor formula, and the constant rescaling preserves the quartic identity and matrix rank. This change of coordinates is fixed when taking derivatives. All minors still vanish on the neighborhood even though its other tensors need not have trace $(1,0)$.

The normalized value has the form $(1-x,y,x,-y)$. Two constant-coefficient minor combinations in the [certificate](planar-combinations.json) give the following polynomial identities over the integers. Each summand is the actual determinant of $M$ after deleting a specified pair of rows.

| Sum | Determinant terms | Value |
| --- | ---: | --- |
| First | 12 | $3583925664076800\,y$ |
| Second | 15 | $99183258820800\,(x^2-x)$ |

Hence a nonzero singular value must be equivalent to $Q=(1,0,0,0)$ or $R=(0,0,1,0)$. The following table gives a null vector and a minor transverse to its spatial derivative. The two halves of a null vector denote differentiation in the first and second coordinate respectively.

| Value | Null vector $j$ | Rows omitted | Direction used | Derivative of minor |
| --- | --- | --- | --- | ---: |
| $Q$ | $(0,0,0,0;\,0,0,0,1)$ | 4, 8 | Second half of $j$ | 5040 |
| $R$ | $(-2,0,-4,0;\,0,-1,0,8)$ | 5, 6 | First half of $j$ | 16320 |

The transverse derivative is computed by replacing one row of the minor at a time by the same row of $M$ evaluated on the indicated half of $j$, then adding the eight determinants. A nonzero derivative certifies rank at least seven: when the base rank is at most six, every one-row replacement still has rank at most seven. The displayed nonzero null vector certifies rank precisely seven, hence spans the whole kernel. The actual derivative must be $\lambda j$. Its differentiated minor is consequently $5040\lambda$ or $16320\lambda$, and must vanish. Thus the augmented equations on a candidate derivative at the chosen value are injective.

These augmented equations consist of the ten quartic equations and the derivatives in both spatial directions of the 45 maximal minors. Their entries are polynomial in the cubic. Injectivity persists near the chosen value and forces zero derivative there. As before, its fiber is open and closed, hence all of the connected domain. This proves the planar theorem using only the quartic necessary condition, which the genuine midpoint hypothesis supplies.

Run `python verify_planar.py` in this directory to reproduce the [receipt](planar-verdict.json). The three polynomial identities were separately expanded in rational polynomial arithmetic. The standalone verifier uses only integer arithmetic and the equivalent grid proof: the degrees in each variable are at most eight, so equality on the full $9\times9$ integer grid implies the polynomial identities, by the univariate root bound applied twice. At the exceptional values all directional derivatives are verified directly by determinant multilinearity. [Independent verification inputs](planar-combinations.json)
