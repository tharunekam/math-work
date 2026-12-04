# A split-quadric pencil for the three residual matching covers

Let \(K\) be the degree-15 pair field and use the integral binary quartics from the adjacent integral-quartic certificate. Write
\(g(X,Z)=aX^4+bX^3Z+cX^2Z^2+dXZ^3+eZ^4\).
The genus-one curve \(W^2=g(X,Z)\) maps to an intersection of two quadrics in projective space by
\([X:Z:W]\longmapsto [X^2:XZ:Z^2:W]\).
Write the coordinates of projective space as \([j:k:l:w]\). The two equations can be taken to be
\[
jl=k^2,\qquad
w^2=aj^2+bjk+(c-\lambda)k^2+\lambda jl+dkl+el^2 .
\]

Use a point \((\xi,\eta)\) on the elliptic curve
\[
\eta^2=\xi^3+c\xi^2+(bd-4ae)\xi+ad^2+b^2e-4ace
\]
and take \(\lambda=-\xi\). The determinant of the symmetric matrix \(A\) for the second quadric, with the sign \(w^2-\cdots\), is \(\eta^2/4\). For the 31 nonempty subset sums of the five known points on each of the three covers' Jacobians, the verifier checks \(\eta\ne0\) and \(\beta=\xi^2-4ae\ne0\). Thus all 93 choices here give smooth quadrics and smooth plane sections. The verifier also checks
\[
(2ad+b\xi)^2-4a\eta^2=(b^2-4a(\xi+c))(\xi^2-4ae).
\]

Each quartic in this packet represents a previously verified locally soluble matching Selmer class. Its points over the completions supply local points of its smooth ambient quadric. The Hasse–Minkowski theorem gives a \(K\)-point on the quadric. Splitting a hyperbolic plane from the four-dimensional form leaves a two-dimensional form whose negative determinant is a square, since the original determinant is a square. Thus the quadric is the split quadric \(\mathbf P^1_K\times\mathbf P^1_K\). A smooth plane section of this split quadric has degree one over either ruling and hence has a \(K\)-point. This existence statement applies to the plane section. Finding a point on the original intersection is a further step.

In the plane \(k=0\), the change
\[
j=(U-\lambda Z)/(2a),\quad l=Z,\quad w=V/2
\]
identifies the plane section with \(U^2-aV^2-\beta Z^2=0\). It has an inverse \(U=2aj+\lambda l,\ V=2w,\ Z=l\).

For mask 8404992 choose the second point recorded in the field36-work halves packet. The attached exact algebraic numbers \(A_0,B_0\) and invertible \(3\times3\) matrix \(T\) satisfy
\[
 T^{\mathsf t}\operatorname{diag}(1,-a,-\beta)T
     =s\,\operatorname{diag}(1,-A_0,-B_0),
 \qquad s\in K^\times .
\]
The field norms of \(A_0,B_0\) are \(-5118,611302\), respectively. The norm of the relative discriminant of \(K(\sqrt{A_0})/K\) is \(2^{31}\cdot3\cdot853\).
The JSON stores each algebraic number as a positive denominator and 15 numerator coordinates in the PARI integral basis for pairpoly. The matrix entries are row-major. The verifier reconstructs the original quartic and the original second point, verifies the changes of variables and both norms, and computes the relative discriminant. All equalities use exact arithmetic. The final invertible transformation makes the search for this plane conic equivalent to a search for a point on
\[
 u^2-A_0v^2=B_0z^2.
\]
A point there gives a hyperbolic basis for the ambient quadric and a new degree-two projection of the original genus-one curve. The proven elliptic rank lower bound is still five.

Run the Python verifier with --gp /path/to/gp in a PARI/GP 2.17.2 environment. The script reads the earlier integral models, original generators, and pair-field definitions in the repository. Its stdout should equal ruling_replay.json. Verification uses only the displayed integral models, points, and algebraic numbers.
