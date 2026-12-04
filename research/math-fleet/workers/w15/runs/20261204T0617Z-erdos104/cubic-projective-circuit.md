# The eleven-point cubic collinearity circuit

Let the eleven labels be integers from −5 to 5, and take the thirteen unordered triples of distinct labels with sum zero. For point variables in the real affine plane, write
$
D_{ijk}=(x_j-x_k)y_i+(x_k-x_i)y_j+(x_i-x_j)y_k
$
in increasing label order. At the cubic realization $(x_j,y_j)=(j,j^3)$, every edge determinant vanishes. The twelve edges in the following construction locally force the thirteenth for all nearby real point configurations. The thirteen first differentials have rank twelve there, and every twelve are independent. These assertions also hold at every invertible affine image of the labeled cubic realization.

## Exact projective implication

Choose the five seeds labeled −5, −4, −3, −1, 0, in that order. A pair identifies the projective line joining its two points. Each new point is the meet of the two indicated lines.

| Label | First pair | Second pair |
|---:|---|---|
| 4 | −4, 0 | −3, −1 |
| 1 | −5, 4 | −1, 0 |
| 3 | −4, 1 | −3, 0 |
| 2 | −5, 3 | −3, 1 |
| −2 | −1, 3 | 0, 2 |
| 5 | −5, 0 | −4, −1 |

The remaining edge is (−3,−2,5). In homogeneous coordinates, make the first four seeds the projective frame $(1,0,0),(0,1,0),(0,0,1),(1,1,1)$, and write the fifth seed as $(X,Y,1)$. Both line joins and point meets are cross products. Removing common polynomial factors from the three coordinates at each step gives

$$
P_{5}=(1,Y,1),\qquad P_{-2}=(A,YA,B),
$$

where $A=-(X-Y)(X^2-2X+Y)$ and $B=-X^3Y+3X^2Y-4XY+X+Y^2$. With $P_{-3}=(0,0,1)$, these three points all lie on the line whose equation is $y=Yx$. The determinant vanishes identically over the rational function field in the two seed parameters.

At the cubic, the seed frame is in general position and every join or meet exists with distinct inputs. Indeed the slope of the line between distinct cubic labels $i,j$ is $i^2+ij+j^2$, and the remaining intersection with the cubic has label $-i-j$. A nonvertical line has at most three cubic intersections and a vertical one has at most one. Each pair of construction lines therefore shares exactly the indicated new point among the labeled points and the two lines are distinct. In the above frame the fifth seed at the cubic has $(X,Y)=(7/6,10/9)$. The exact checker also verifies that specializing all reduced polynomial coordinates at that value recovers the transformed cubic points and that every resulting point vector is nonzero. These nondegeneracies persist in a neighborhood. The rational identity thus holds on the nearby configurations produced from five arbitrary seeds. Collinearity and its projective construction are preserved under any invertible affine transformation.

## Smooth constraints and drift

Keep all eleven point variables in a finite affine chart about the cubic configuration. Map them to the ten ordinary coordinates of the five seed points and to the twelve signed determinants for the constructed edges. Order the variables by the displayed construction. The Jacobian is block lower triangular. Its initial block is the identity, and its next six diagonal blocks consist of two normals to the construction lines for the current point. Distinct lines meeting in the affine chart have independent normals. Hence this map supplies smooth local coordinates, written $(u,r)$, by the inverse function theorem. At $r=0$ the twelve collinearities determine each new point uniquely from the earlier ones. The projective calculation proves that the omitted determinant, written $g(u,r)$, satisfies $g(u,0)=0$ throughout the seed neighborhood. On a smaller product neighborhood the fundamental theorem of calculus gives the exact formula

$$
g(u,r)=\sum_{a=1}^{12}r_a\int_0^1 \partial_{r_a}g(u,sr)\,ds.
$$

The lexicographic edge order is that in the accompanying JSON file. A generator of the left kernel of the full signed-determinant Jacobian at the cubic is

$$
\lambda=(1,-5,10,-5,20,-25,10,-25,-15,100,100,-160,280).
$$

For direct verification, put $m_e=i^2+ij+j^2$ and take the three coefficients of $L_e$ to be $(j-k,k-i,i-j)$. The differential of $D_e$ on the cubic is $L_e(dy-m_e\,dx)$. The checker multiplies the integer 13-by-22 Jacobian by the proposed left kernel vector, computes the rank as 12, and checks that every single-row deletion preserves that rank. Affine changes of the physical point coordinates scale every determinant by the same nonzero constant and induce an invertible change of its variables, preserving the left kernel.

In particular if $P_q\to P_*$ is a sequence tending to the cubic or an invertible affine image, $\epsilon_q>0$ tends to zero, and all $D_e(P_q)/\epsilon_q\to R_e$, then $\sum_e\lambda_eR_e=0$. To see this, express the weighted sum as a linear combination of the twelve $r_a$ using the integral formula. All its coefficients tend to zero because the weighted sum has zero derivative in each residual coordinate at the limit. Each $r_a/\epsilon_q$ is bounded. The seed coordinates need only converge. There is no condition on their rate of convergence relative to $\epsilon_q$.

## Reproducible enumeration

Run `python3 check-cubic-projective-circuit.py` with SymPy installed. The script enumerates all 462 five-seed subsets. At each stage it adds an unknown label admitting two edges whose other labels have already been constructed. This closure is independent of the tie order because adding points can only create further usable edges. The final closure sizes 5, 6, 7, and 11 occur for 230, 116, 48, and 68 seeds respectively. For the deterministic construction of each successful seed set the checker computes the omitted determinant over the polynomial ring `QQ[X,Y]` and verifies it is exactly zero. It separately checks the explicit construction above, including its specialization at the cubic frame. The full enumeration and exact integer Jacobian results are in `cubic-projective-circuit-check.json`.

The circuit conclusion is local at this labeled realization. The projective calculation proves a generic implication on the specified construction chart. It does not assert an identity with constant coefficients among the thirteen determinants on every eleven-point configuration, or a global result for arbitrary real unit circles.
