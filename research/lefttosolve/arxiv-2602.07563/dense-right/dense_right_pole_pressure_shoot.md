# Verified shooting of the balanced pressure on the natural circle

The physical limiting pressure germ of the dense 2k-by-2k matching problem continues along the two conjugate natural circular arcs
\[
 v(t)=\frac{4t\mathbin{\pm}2i(1-t^2)}{1+t^2},\qquad
                 0\le t\le27/32 .
\]
The upper endpoint is \((3456+590i)/1753\). The result concerns the fixed real quantile interval and gives local enclosures of its pressure fields throughout the arc. It does not supply finite-board scalar descent or assert that this finite arc overlaps the existential near-pole sector.

## Mixed boundary conditions in two scalar unknowns

On \(0\le x\le l=1/2\) use
\[
 X=1-x,\quad Y=1/2+x+vfg,\quad E=X-vf,\qquad
 U=(f,g),\qquad U'=G(x,U,v)=\left(-1/Y,\ (1-vg/Y)/E\right),
 \quad g(0)=0,\quad f(l)=0 .                                        \tag{1}
\]
If Y and E are nonzero, then \(y=x+vfg\) satisfies \(y'=Xg'\): differentiate and use (1). Therefore \(f=\int_x^l1/Y\), \(g=\int_0^x y'/X\), recovering the original pressure equation. Conversely it implies (1) on the same regularity domain. The time density for r=2x is \(\beta=1/(2YE)\).

Each spectral enclosure is a closed disk centered at \(v_c\). A continuous trial \(P(x,v)=p(x)+(v-v_c)s(x)\) and a continuous two-by-two matrix B(x) are chosen numerically before verification. All profiles are spatially piecewise cubic Hermite splines. Their enforced exact endpoints have \(P_2(0)=P_1(l)=0\), \(B_{21}(0)=B_{12}(l)=0\), and \(B_{11}(0)=B_{22}(0)=1\) (here indices start at one). Every B(x) is verified invertible. In particular \(B_{11}(l)\ne0\). Put \(U=P+Bh\). Then
\[
 h'=S(x,h)=B^{-1}[G(x,P+Bh,v)-P'-B'h],
 \qquad h_2(0)=h_1(l)=0.
\]
Integrate the first component backwards from l and the second forwards from zero. For the resulting map in the unrestricted complex sup norm on the two components, sufficient residual and derivative bounds are
\[
 e=\max_i\int_0^l |S_i(x,0)|dx,\qquad
 L=\max_i\int_0^l\sup_{\|h\|_\infty\le R}
       \sum_j |[B^{-1}(G_U(x,P+Bh,v)B-B')]_{ij}|dx .
\]
They hold uniformly on the whole spectral disk. If \(L<1\) and \(b=e/(1-L)<R\), then the map has a unique fixed point in the radius-R ball, with actual norm at most b. Holomorphy follows by iteration in the fixed function space. All tests are strict; the checker requires \(2.5b<R\).

To glue neighboring disks at a common spectral point w, the old root has initial f within \(b_{old}\) of \(P_{old,1}(0,w)\). Viewed in the new coordinates its initial h is \((f(0)-P_{new,1}(0,w),0)\), by the exact matrix values at zero. While the solution remains in the new radius-R ball, each component changes by at most \(e+LR\), by the same residual and derivative integrals. Consequently
\[
 |P_{old,1}(0,w)-P_{new,1}(0,w)|+b_{old}+e_{new}+L_{new}R_{new}<R_{new}
\]
prevents the old solution from reaching the boundary of the new ball. The two profiles agree by the new uniqueness theorem. Either direction of this test suffices. The strict margin also proves local agreement about the common point. For the first spectral cell at 2i, the original normalized profile is \((y-x)/[x(l-x)]=v\,R(1/Y)L_0(G_2)\) with R the upper directional mean and L₀ the lower directional mean from zero. Directed continuous-cell integration bounds this norm below four, anchoring the solution by the known unique left pressure solution. The pressure derivative \(2\int f/E\) and its primitive thus continue along the verified arc.

## Continuous polynomial enclosures

The numerical trial generator uses the real spatial RK4 method at the spectral center, a scalar Newton adjustment of f(0), its two variational columns and a spectral sensitivity. It combines the two columns to approximate a column whose first terminal coordinate vanishes and adjusts the sensitivity for the mixed endpoint data. These constructions only select arbitrary binary64 spline nodes and slopes. The proof does not assume numerical convergence or accuracy of these selections.

On each cell with left coordinate x₀ and width H the two variables are \(s=(x-x_0)/H\in[0,1]\) and the normalized spectral displacement of modulus at most one. A Taylor enclosure stores the six total-degree-at-most-two coefficients, each an outward complex disk, and an absolute uniform remainder. Products keep all terms of degree at most two; the bound on omitted products is obtained by multiplying the sums of the coefficient moduli at each degree and the nonnegative remainder bounds. For reciprocals the code inverts the constant coefficient, matches all linear and quadratic coefficients, then bounds the remainder by the modulus of the polynomial reciprocal defect divided by the verified nonzero lower bound on the original function. This is valid without convergence of a formal infinite Taylor series. Individual range disks are obtained by summing the nonconstant coefficient moduli and remainder. Matrix inverses use the complex two-by-two adjugate and require determinant disks disjoint from zero.

Concretely for endpoint values p₀,p₁ and slopes d₀,d₁ the exact Hermite interpolant is
\[
 p_0+H s(d_0+a s+c s^2),\quad
 a=3(p_1-p_0)/H-2d_0-d_1,\quad c=d_0+d_1-2(p_1-p_0)/H .
\]
The value enclosure charges \(H|c|\) for its omitted cubic. Its spatial derivative is exactly quadratic, \(d_0+2as+3cs^2\). Therefore all pieces interpolate their stated endpoints and the boundary and continuation conditions are exact. The residual and full analytic Jacobian are evaluated from (1) with these continuous enclosures, multiplied by the enclosed inverse matrix, and integrated by directed cell sums in both components. The prospective h ball is represented by independent uniform remainder bounds on both components.

The complex disk operations and binary64 guards are those of the prior left-physical verifier (b6219bdb858f3e78f1e15a0834672c62f004ec8e), with no new transcendental enclosure. Each scalar positive-operation Taylor remainder, norm or integration formula has fewer than 30 operations between guards; the guard is \(4\cdot10^{-14}(1+|s|)\). The code requires IEEE binary64 with nearest rounding and rejects hardware invalid operations, division by zero or overflow on successful runs. Its parameters in the stated commands are dyadic where exact grid endpoints are needed. The rational arc has derivative magnitude at most four, hence its full closed cell of width 1/M is in the disk of radius 2/M at the midpoint image, with a guard on center evaluation.

## Reproduction

Compile with the two strict floating-point options. The extra join commands compare the endpoint certificate of each sweep with the next sweep despite changes of spatial and spectral mesh. Every certificate is generated solely from its (N,v) inputs, including for those joins.

~~~sh
g++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math dense_right_pole_pressure_shoot.cpp -o dense_right_pole_pressure_shoot
./dense_right_pole_pressure_shoot 1024 2048 0 1472
./dense_right_pole_pressure_shoot 2048 4096 2944 3264
./dense_right_pole_pressure_shoot 4096 8192 6528 6912
./dense_right_pole_pressure_shoot join 1024 2048 1471 2048 4096 2944
./dense_right_pole_pressure_shoot join 2048 4096 3263 4096 8192 6528
~~~

For reuse on a finer spectral box, the source exposes \(\texttt{standalone(n,v,mesh)}\), returning a proof with the actual radius in \(\texttt{inner}\). Calling \(\texttt{verify(mesh,v,proof.inner,false,\&envelope)}\) stores a per-cell disk for Y, E and β, as well as disks for T, E(0) and \(\int_0^1\beta(1-2x)(2-2Y)dr\). Use a successful link comparison at a shared spectral point to identify the local solution with the connected sweep. The latter integral equals the balanced AB interaction in the scalar saddle action.
