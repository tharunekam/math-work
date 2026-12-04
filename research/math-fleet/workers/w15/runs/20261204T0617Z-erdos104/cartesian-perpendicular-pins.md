# What Cartesian-product estimates prove for perpendicular pins

**Research note, not a Lean verification or an unrestricted Erdős 104 result.** The count of three-rich unit circles through points supported on **two perpendicular lines** is uniformly `O(n^(12/7))`, where `n` is the total number of input points. More specifically, for `N` blue points on one line and `T` off-line pins on the perpendicular line, the count `H` of pin-circle pairs is `o(TN)` throughout the range `T/√N → ∞` as `N → ∞`. Neither assertion requires a lower bound on the pin height, arithmetic restrictions, or a separation assumption on pin deficits. The much stronger pin-relative target, uniform for arbitrarily large `N` compared with `T`, is not settled.

This is an application of published incidence theorems, not a claim that this special case was previously open. The inherited site report (note 1015405) already cites Raz–Sharir–de Zeeuw for `T ≥ N^(2/3+δ)`. The new audit supplies the exact surface test, identifies the sharper permutation already available in their unbalanced theorem, and checks why blocking does not fill the sparse-pin gap. The pin-group bounds discussed in other notes have different hypotheses and quantifiers.

## 1. Reduce actual circles to a real Cartesian product

By a rigid motion take the blue line as the horizontal axis, and the pin line as the vertical axis. For a circle through distinct `(x,0),(y,0)` and `(0,h)`, with `h≠0`, the checked geometric elimination in `PinAnnuli.lean` gives

\[
(s+Y)(u+Y)=4Y,\qquad s=x^2,\quad u=y^2,\quad Y=h^2.
\]

Define `S={x²:x∈B}` and `D={h²:h is an off-line pin}`. Write `m=|S|≤N` and `q=|D|≤T`. For each counted pin-circle pair choose its two blue contacts in increasing order of original `x` (the circle meets a line at most twice). The resulting ordered triple `(s,u,Y)` belongs to `S×S×D` and lies on

\[
F(s,u,Y)=(s+Y)(u+Y)-4Y=0.
\]

Each triple has at most eight lifts: at most two signed values for each of `x,y,h`. Three selected planar points are noncollinear because `x≠y` and `h≠0`, so they determine at most one circle. This proves `H≤8·|Z(F)∩(S×S×D)|`. If all pins are positive the factor eight can be replaced by four. We do not need an equality or a converse to the elimination identity. Diagonal triples `s=u` are allowed: distinct original blue points then have opposite signs and cause no multiplicity problem.

For clarity about fibers: fixed physical `(s,Y)` with `Y>0` gives a unique `u=4Y/(s+Y)−Y`; fixed `(s,u)` allows at most two `Y` because the defining polynomial is monic quadratic in `Y`. Over the complex numbers the exceptional chart `s+Y=0` contributes only the line `s=Y=0` on the surface; symmetrically for the other blue coordinate. These complex fibers cannot occur at the physical `Y>0`. The singular/exceptional curves of a derivative test need not be removed from the actual count: the published incidence estimates apply to all zeros of the non-special polynomial.

## 2. Irreducibility, variables and the group-like alternative

Regard `F` as a polynomial in `u` over `ℂ[s,Y]`. Its coefficients are `s+Y` and `Y(s+Y−4)`, which are relatively prime: the irreducible linear polynomial `s+Y` does not divide the second coefficient, whose specialization at `s=−Y` is `−4Y`. Thus `F` is primitive and linear over the fraction field, hence irreducible in `ℂ[s,u,Y]`. It has total degree two. Its three partial derivatives `u+Y`, `s+Y`, and `s+u+2Y−4` are all nonzero polynomials. In particular no permutation makes it a cylinder over a coordinate plane.

On the dense rational chart `s+Y≠0` put `u=f(s,Y)=4Y/(s+Y)−Y`. If the surface were locally coordinatewise equivalent to addition on a generic neighborhood, then there would be local one-variable analytic coordinates `a,b,c` with `a(s)+b(Y)+c(f(s,Y))=0`. Shrinking away from zeros of derivatives, differentiation gives

\[
R=\frac{f_s}{f_Y}=\frac{a'(s)}{b'(Y)}.
\]

Consequently `∂_Y(R_s/R)=0` there. This rational formulation uses no global choice of a complex logarithm. It is the necessary half of the usual mixed-logarithmic derivative test. The generic local coordinate description is precisely the exceptional surface alternative in Raz–Sharir–de Zeeuw, Theorem 1.1(ii); see also the rational derivative-test presentation in the primary paper *On Four-Rich Points Defined by Pencils*, Section 1.1 (sources below).

Write `L=s+Y` and `D₀=L²−4s`. Direct differentiation gives

\[
f_s=-4Y/L^2,\quad f_Y=-D_0/L^2,\quad R=4Y/D_0,
\qquad \partial_Y(R_s/R)=\frac{2(L^2-4Y)}{D_0^2}.
\]

At `(s,Y)=(1,2)` the chart is regular, `f=2/3`, `D₀=5` and the last expression is `2/25`. Thus its numerator is a nonzero polynomial. The contradiction with the generic exceptional alternative is not based merely on whether this single test point lies on the theorem's exceptional curve: a rational function that vanishes on a nonempty Euclidean-open subset of this two-coordinate complex chart must vanish identically. Equivalently, the nonvanishing locus is two-dimensional and cannot fit in the one-dimensional exceptional subvariety. This rules out additive coordinates, including the local forms that encode multiplicative or other one-dimensional algebraic groups. On the surface, `L²−4Y=L(s−u)`: the observed vanishing on the fixed-point diagonal is a proper curve and causes no failure of the test.

## 3. Apply the real and complex theorems with the correct ordering

**Primary references.**

* Orit E. Raz, Micha Sharir, Frank de Zeeuw, *Polynomials vanishing on Cartesian products: The Elekes–Szabó Theorem revisited*, Duke Math. J. 165 (2016). [Authors' full paper, Theorems 1.1–1.2](https://arxiv.org/pdf/1504.05012), [peer-reviewed conference version](https://doi.org/10.4230/LIPIcs.SOCG.2015.522). The complex theorem requires irreducibility and three non-identically-zero partials. Its balanced exponent is `11/6`; its unbalanced estimate is the minimum over three choices of distinguished coordinate.
* József Solymosi and Joshua Zahl, *Improved Elekes–Szabó type estimates using proximity*, J. Combin. Theory Ser. A 201 (2024), 105813. [Authors' paper, Theorem 1.4](https://arxiv.org/pdf/2211.13294), [journal DOI](https://doi.org/10.1016/j.jcta.2023.105813). For an irreducible noncylindrical non-group-like complex polynomial and **real** finite coordinate sets of sizes `a≤b≤c`, the bound is `O_d((abc)^(4/7)+b√c)`. The degree-only implicit constant is harmless here (`d=2`). We permute variables when sorting sizes, which preserves all hypotheses.
* [*On Four-Rich Points Defined by Pencils*, Section 1.1](https://doi.org/10.1007/s00454-026-00884-0) gives the exceptional alternative and the rational derivative test in this form. The computation in Section 2 above supplies the complete non-specialness argument without a black-box symbolic test.

For `T≤N`, enlarge the two blue squared-coordinate sets to size `N` and the height-squared set to size `T` if necessary. All added values may be real; this only increases the upper bounding count. Sort the sizes as `T,N,N`. Solymosi–Zahl gives

\[
H\ll (TN^2)^{4/7}+N^{3/2},\qquad
\frac H{TN}\ll\frac{N^{1/7}}{T^{3/7}}+\frac{\sqrt N}{T}.
\]

In particular this is `o(TN)` whenever `T/√N→∞`. It gives `H=O(N^(12/7))` when `T` is comparable to `N`. For comparison, RSDZ Theorem 1.2 already gives

\[
H\ll N^{7/6}T^{2/3}+N^{3/2}+N^{1/2}T+N
\]

by taking a **blue** coordinate (size `N`) as the distinguished variable in their first expression. The ratio of its first term to `NT` is `(√N/T)^(1/3)`, and the second ratio is `√N/T`, so the same threshold follows. Taking the **pin** coordinate instead gives the weaker `N^(4/3)√T+T+N√T`, which explains the sufficient `N^(2/3+δ)` range mentioned in the site brief. The refined threshold is not being attributed to a new incidence theorem.

For `T≥N`, the sorted sizes are `N,N,T` and Solymosi–Zahl gives

\[
H\ll (N^2T)^{4/7}+N\sqrt T.
\]

Alternatively partition only the pins into `ceil(T/N)` blocks: each pair is counted exactly once, so the balanced bound gives `H≪T N^(5/7)` and `H/(TN)≪N^(−2/7)`. Either estimate suffices when `N→∞`. All these formulas are upper bounds for finite families, with an absolute implied constant after fixing this degree-two polynomial.

### A uniform corollary in total planar point count

Let `P` be any `n`-point subset of the union of two perpendicular lines. Every circle containing at least three distinct points of `P` meets one of the lines in two of those points. Choose such a line as blue and a third point off that line as pin. This includes circles passing through the intersection of the two lines: the third point is still off the chosen line. Count both orientations. In each, pad the two squared-blue sets and the squared-pin set to size `n`; the balanced real estimate applies. Therefore the number of **distinct** three-rich unit circles is `O(n^(12/7))`, independent of the location and orientation of the perpendicular lines and of the split of points between them. A circle may be counted in both orientations, which is harmless for this upper bound. In particular this restricted support model obeys `o(n²)` for every size ratio.

## 4. Why balancing by blue blocks does not solve the stronger thin-pin budget

Suppose `T<N` and divide the blue coordinates into `k=ceil(N/T)` blocks of size at most `T`. There are **two** blue-coordinate slots. A counted circle may have its contacts in different blocks, so a valid decomposition has up to `k²` ordered pairs of blocks, not `k`. Applying the balanced `T^(12/7)` bound to each block product gives only

\[
H\ll k^2 T^{12/7}\ll N^2T^{-2/7}.
\]

The ratio to `NT` is `O(N/T^(9/7))`, useless when `T≪√N`. A random subsample of `T` blues keeps a specified distinct original pair with probability `T(T−1)/(N(N−1))`; it has the same two-slot loss. The fact that an individual map `u=f(s,Y)` decreases with `s` means one fixed pin does not populate every ordered pair of consecutive blocks, but different pins can use different block pairs. To turn that monotonicity into a better count one must prove a joint concentration or overlap estimate; it does not follow from the balanced theorem.

For the extreme example `T=ceil(log N)`, the `N^(3/2)` term in the unbalanced bound already exceeds the elementary `TN` scale. Thus none of these applications establishes the pin-relative `o(TN)` for every `T→∞` and unbounded `N`. Approximate additive behavior at small deficits is not an exact counterexample. Nor does two-line support cover general planar configurations. The geometric elimination has a Lean receipt; the published incidence theorems, differential argument, and their corollaries in this note are **ordinary mathematical deductions, not kernel-checked declarations**.
