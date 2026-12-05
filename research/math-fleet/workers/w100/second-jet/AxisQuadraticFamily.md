# Quartic-only rigidity of a seven-parameter quadratic family

Let \(V\) be a finite-dimensional real Euclidean space with a fixed unit vector \(a\). For a base point \(x\) and an input vector \(v\), write
\[
 s=|x|^2,\quad t=|v|^2,\quad z=\langle a,x\rangle,\quad
 u=\langle a,v\rangle,\quad r=\langle x,v\rangle.
\]
Let \(\alpha_0,\ldots,\alpha_6\) be real constants and define the symmetric cubic-tensor field \(C\) by its scalar cubic
\[
\begin{aligned}
 C(x)(v,v,v)=3\bigl(
 &\alpha_0sut+\alpha_1su^3+\alpha_2zrt+\alpha_3zru^2\\
 &+\alpha_4z^2ut+\alpha_5z^2u^3+\alpha_6r^2u
 \bigr).                                                   \tag{1}
\end{aligned}
\]
If JD Jones's quartic
\[
 Q_C(DC)(v)
   =2C(v,(DC)_v(v,v))+5(DC)_{C(v,v)}(v,v)
        -4(DC)_v(v,C(v,v))                                 \tag{2}
\]
vanishes on any nonempty open set of base points, then \(C=0\).

This theorem uses the quartic equation alone. It covers the displayed seven-parameter family in every dimension. The unrestricted homogeneous degree-two problem remains open in this research packet.

The formulas in (1) are equivariant under every orthogonal transformation fixing \(a\). The actual midpoint quartic in (2) is from JD Jones's Euclidean midpoint-rigidity development. [Original source](https://github.com/JD-Jones-ASES/EuclideanMidpointRigidity/tree/4929a3c843e8b8c2905581575d9d5644694e0c79)

## Three dimensions

Take \(a=e_2\). The replay constructs (1) as a polynomial in independent variables \(x_0,x_1,x_2,v_0,v_1,v_2,\alpha_0,\ldots,\alpha_6\). If the bracket in (1) is denoted by \(P\), then
\[
 C_{ijk}(x)=\tfrac12\,\partial_{v_i}\partial_{v_j}\partial_{v_k}P(x,v).
\]
Every resulting coefficient is an integer polynomial. The replay differentiates these coefficients in the base variables to obtain the actual \(DC\), then expands the three contractions in (2).

Every coefficient of the resulting vector polynomial is a quadratic form in the seven parameters. Regard the twenty-eight monomials
\(\alpha_i\alpha_j\), \(0\le i\le j\le6\), as separate unknowns. The coefficient matrix has 117 rows and 28 columns. An exact twenty-eight-by-twenty-eight minor has determinant
\[
 -42542156391191755578408960000000.
\]
The receipt gives the complete row labels and parameter-pair column convention.

The matrix has full column rank. Therefore (2) forces every \(\alpha_i\alpha_j=0\), including each square \(\alpha_i^2\). Every parameter is zero.

## Every dimension at least three

Choose an orthogonal three-dimensional subspace containing \(a\), and restrict the base and input vectors to it. For the family (1), the vector \(C(x)(v,v)\) belongs to the span of \(a,x,v\). Polarization gives the same closure property for all bilinear evaluations needed in (2). Differentiating along a base direction in the subspace preserves this property.

Consequently the restriction of (2) is exactly the three-dimensional quartic of the restricted field, with the same seven real parameters. The preceding nonzero minor forces all seven parameters to vanish. Hence the original field is zero in the entire ambient space.

## Two dimensions

In a plane containing the axis, the Gram identity gives
\[
 sut-su^3+2zru^2-z^2ut-r^2u=0.                              \tag{3}
\]
Thus the seventh term in (1) can be eliminated. Write the resulting six coefficients as
\[
 \beta_0=\alpha_0+\alpha_6,\quad
 \beta_1=\alpha_1-\alpha_6,\quad
 \beta_2=\alpha_2,\quad
 \beta_3=\alpha_3+2\alpha_6,\quad
 \beta_4=\alpha_4-\alpha_6,\quad
 \beta_5=\alpha_5.
\]

The exact coefficient matrix for the twenty-one products \(\beta_i\beta_j\) has rank twenty. Its real nullspace is one-dimensional. The integer generator in the receipt has entries
\[
 \kappa_{00}=-6865875,\qquad \kappa_{55}=3939576
\]
at the two indicated diagonal positions.

If the quartic vanishes, the product vector equals \(\lambda\kappa\) for a real \(\lambda\). The nonnegative squares \(\beta_0^2\) and \(\beta_5^2\), together with the opposite signs displayed above, force \(\lambda=0\). Every product, and therefore every \(\beta_i\), is zero. Equation (3) then gives \(C=0\).

The replay checks (3), performs exact rational elimination of the full matrix, and verifies its complete integer null vector.

## One dimension and open-set identities

In one dimension all seven monomials in the bracket of (1) are the same. Let \(\alpha\) be the sum of their coefficients. The single quartic coefficient is \(54\alpha^2\), so the field is zero.

For every dimension the quartic expression is a polynomial in the base and input variables. Its vanishing on a nonempty open base set, for every input, makes it an identity. This justifies using the coefficient matrices even when the original equation was supplied only locally.

## Verification scope

Run `verify-axis-quadratic-family.js` with Node.js to reproduce the exact coefficient matrices, rational eliminations, determinant and Gram identity. Its source and receipt accompany this proof. Lean formalization remains pending.

