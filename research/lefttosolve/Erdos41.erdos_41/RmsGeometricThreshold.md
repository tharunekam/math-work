# Finite pair charges clearing cubic price 3/2

Use base $A=512$, $B=511$, $J=65536$ geometric bins, offsets $0\le d\le3072$, and common exponent $E=12300$. The physical caps, rank endpoints, vertex weights, smoothing length and test heights are the geometric ones from QuarterGeometricThreshold.md. The vertex charge is $4D^2W_j^4$ with $D=96$. For $j\le k$ and $d=k-j$ use the symmetric integer pair coefficient
$$v_{jk}=x_d W_j^2+y_d W_k^2,$$
where $(x_d,y_d)$ belongs to the eleven-step table in RmsGeometricScalar. Each table entry satisfies $x_d^2+y_d^2\le2D^2$, so Cauchy gives $2v_{jk}^2\le4D^2(W_j^4+W_k^4)$. Values outside the cutoff may be set to zero. PairChargeEnergy applies to these independent pair coefficients.

Relative to the previous formula for $Z$, multiply its first summand at each offset by $x_d$ and its second by $y_d$. The bin widths, test levels and orientation counts are the same. Both terms follow separately by multiplying their explicit geometric monomials. The primitive and exceptional budgets acquire a common factor of $D^2$. The verifier certifies all 3073 shift and coefficient tests by integer arithmetic, obtains
$$2(A^4-B^4)^4 Z^2>
3D^2A^{2E}\big(8J(A^4-B^4)+16A^4\big)\big(J(A^{12}-B^{12})+2A^{12}\big),$$
and also evaluates the unnormalized 33-million-bit comparison directly. The normalized strict margin exceeds 2120 ppm, the direct margin exceeds 6046 ppm. No floating-point values enter either acceptance condition.

The integer dilation with rank scale $2t$ and physical scale $12t^3$ then gives $2a_i>3i^3$ somewhere on each rank shell $(2t\,511^{262144},2t\,512^{262144}]$. Hence the original counting liminf is at most $(2/3)^{1/3}$. This is a proper upper bound on the open zero-liminf question. Numeric receipt and Lean kernel verification are tracked separately.
