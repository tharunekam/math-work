# A sharp error bound for the two Vega13 selector orbits

For a normalized nonnegative weighting \(w\) of the registered Vega13 graph, write \(u=R(w)\) for the average over its eight automorphisms. Let \(d\) be the common weight of \(u\) on \(D=\{5,6,8,9\}\), and put \(\Delta=\tfrac12\|w-u\|_1\). Let \(m(w)\) be the minimum **unordered** edge energy of a half. Assume the twelve distinct images of the full-mask and pivot policies \((368,9)\) and \((428,10)\) are feasible on \(w\). Then

\[
 m(w)\leq\frac3{160}-\frac65(d-1/8)^2+\frac9{80}\Delta^2 .
\]

The coefficient \(9/80\) is best possible for the averaged energy of these two policy orbits with respective weights \(1/5,4/5\). In particular their minimum certifies \(m(w)<1/50\) when \(\Delta<1/\sqrt{90}\). On the closed radius-\(1/40\) neighborhoods of the invariant centers in [the neighborhood theorem](Noninvariant-neighborhood.md), the upper bound becomes \(9681/512000\), a gap of \(559/512000\) below \(1/50\).

## The quadratic correction

Let \(E(s)=\sum_{\{i,j\}\in E}s_i s_j\). For a fixed policy, the selector takes every available weight on the mask \(F\) and the residual half mass at \(p\). Its linear change under a perturbation \(v\) equals \(v\) on \(F\), \(-\sum_{i\in F}v_i\) at \(p\), and zero elsewhere. Call this map \(L_{F,p}\). Average over the eight permutations \(g\). For \(v=w-u\), the linear terms in each averaged energy vanish since \(\sum_g gv=0\). The invariant central energy for the two policy orbits is the exact expression \(3/160-(6/5)(d-1/8)^2\). The excess is the quadratic form

\[
 Q(v)=\frac1{40}\sum_g\big[E(L_{368,9}gv)+4E(L_{428,10}gv)\big].
\]

On each automorphism orbit the coordinates of \(v\) sum to zero. For \(\Delta>0\), the vector \(v/\Delta\) is a convex combination of the 36 unit transfers \(e_i-e_j\) with \(i,j\) in the same orbit. Move deficit mass to surplus mass within each orbit. The total transferred is \(\Delta\), and no vertex can receive and supply in that decomposition. Conversely, a combination sharing such a sign pattern has total variation equal to the sum of its coefficients.

The checker computes the \(36\) by \(36\) integer matrix \(A\) whose entry is 80 times the symmetric polarization of \(Q\) on the corresponding pair of transfers. Thus \(Q(v/\Delta)=\lambda^t A\lambda/80\) for the transfer coefficients. Among the 24 transfers outside \(D\), every entry of the restricted matrix is zero. Holding the transfers in \(D\) and the total weight of the other transfers fixed, the objective is affine in the allocation of that other weight. A maximum may place it all on one transfer. The \(D\) transfers can be taken to go from one sign class of \(D\) to the other. There are fourteen nonempty proper choices of positive class, each admitting at most four directed transfers. This reduces the problem to simplices on at most five vertices. All the sign-compatible simplices consist of perturbations with the intended total variation.

## Exact maximization on the faces

Consider a maximizing point on a face of smallest possible support \(S\). At that point all support coordinates are positive, so stationarity on the simplex gives \(A_S\lambda=\mu{\bf1}\), \({\bf1}^t\lambda=1\), and \(\mu=\lambda^t A_S\lambda\). If the bordered linear system has a nonzero homogeneous solution \((h,\nu)\), then \(A_Sh=\nu{\bf1}\) and \({\bf1}^t h=0\). Multiplying the first equation by \(\lambda^t\) shows \(\nu=0\). The objective is constant along \(\lambda+t h\) until it meets a proper face. This contradicts smallest support. Every maximum consequently appears among the nonsingular bordered systems with positive solutions, including the one-vertex faces.

The independent exact enumeration found 2,174 distinct nonempty supports. Of these, 262 bordered systems are singular, 1,512 have a solution with at least one nonpositive coefficient, and 400 yield a positive stationary point. Fraction-free elimination and Cramer's rule give maximum \(\mu/80=9/80\). Eight of the enumerated faces attain this value. For example, the direction
\[
 v/\Delta=\tfrac58(e_1-e_2)+\tfrac38(e_5-e_9)
\]
attains it. The physical example in the accompanying receipt takes invariant weights \((a,b,c,d)=(1/100,9/100,1/10,1/8)\) and \(\Delta=1/1000\). Direct evaluation verifies feasibility of all sixteen images with multiplicity and gives weighted-average numerators \(48000000\) before perturbation and \(48000288\) after it, on denominator \(2560000000\). A smaller coefficient therefore fails already on a feasible positive weighting.

Combining the correction with the invariant energy gives the displayed theorem. The earlier closed tube has \(\Delta\leq3/80\). Substitution gives \(3/160+(9/80)(3/80)^2=9681/512000\). The sharpness assertion concerns the averaged policy energy. The actual minimum can use every feasible half.

## Reproduction

Run the adjacent [standalone checker](check_sharp_orbit_error.mjs) with Node. It reconstructs all automorphisms and the transfer matrix from the original Lean graph guard, solves all faces using exact integers, and independently evaluates the physical example. Its complete counts, extreme supports and example weights are in [the numerical receipt](sharp-orbit-error.json).
