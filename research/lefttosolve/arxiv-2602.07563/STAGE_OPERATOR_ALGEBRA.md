# Stage products, prefix trace Gram, and an exact obstruction to a common positive realization

Use the original queue and the off-diagonal zero-dynamics reduction. The parameters are `1≤k≤m`, with arbitrary real stage weights `w_i`. The matching profile is `w_i=mn/[k(n−k+i)]`; the more general weights here are used only to test a proposed simultaneous operator construction.

Indices `i` increase chronologically. Write `D=k(k+1)/2`. In unnormalized off-diagonal coordinates let `c` be the value at zero and `ℓ` the fixed terminal output row from `SPECTRAL_REDUCTION.md`; `ℓc=1`. Let `A_i` be the contribution of the unit weight at stage `i` to the off-diagonal transfer matrix. Then the original algebra gives

\[
 A(w)=\sum_i w_i A_i,\qquad
 B(w)=(I-c\ell)A(w)=\sum_i w_i B_i.
\]

The determinant ratio uses this `D`-dimensional numerator matrix. Additional zero modes do not affect any positive power trace. This common unreduced representation avoids assuming a parameter-independent minimal quotient for arbitrary profiles.

## 1. Chronological products collapse to rank one

The disturbance matrix before multiplication by `(I−K)⁻¹` has both its rows and its off-diagonal input columns in stage `i`. The triangular propagator `(I−K)⁻¹` can send it only to stage `i` and later stages. Consequently `A_i` has columns only in stage `i` and rows only in stages at least `i`, so

\[
 A_iA_j=0\quad(i<j).
\]

Define `a_i=ℓA_i` and `b_i=B_i c`. Direct multiplication now proves

\[
 \boxed{B_iB_j=-b_i a_j\quad(i<j).}\tag{1}
\]

Let `L_i=E X_i` and `G_i` be the nonnegative covariance coefficient in the independently proved second-trace identity. Thus `a_i c=L_i`, and for `i<j`,

\[
 \operatorname{Tr}(B_iB_j)=-\operatorname{Cov}(X_i,X_j)=G_i.
\]

Equation (1) therefore gives `a_j b_i=−G_i`. For three distinct chronological stages `i<j<l`, another application of the stage support gives

\[
 a_jB_l=\ell A_j(A_l-ca_l)=-L_j a_l,
\]

and hence

\[
 \boxed{\operatorname{Tr}(B_iB_jB_l)=-L_jG_i\le0.}\tag{2}
\]

This is an ordered word, not the symmetrized cubic coefficient. For `(k,m)=(4,4)` the ordered word `(2,3,4)` has trace `−13/576`. The opposite cyclic orientation may contribute differently. Thus a proof that assigns a positive weight to every ordered stage word would be false even before considering high orders.

## 2. The nonnegative-stage generalization fails at order six

Take `m=4`, `k=4`, and observe only the third unweighted occupation `X_3`, so `w=(0,0,1,0)`. The stage has horizon `Exp(1)`. The entry population is one, two, or three with respective probabilities

\[
 5/24,\quad 5/12,\quad 3/8.
\]

For a direct derivation, the first stage leaves its initial particle alive with probability `3/4`, so the second stage begins with one or two particles with probabilities `1/4,3/4`. Conditional on two particles in the second stage, whose horizon is `Exp(2)`, the survivor counts zero, one, and two have probabilities `1/6,1/3,1/2`. Conditional on one initial particle the survivor probabilities are `1/3,2/3`. Adding the fresh third particle gives the displayed entry law.

Let `F_h` be the transform of the rate-one stage occupation starting from `h` particles. The first-event equations are

\[
 F_0=1,\qquad F_h=\frac{1+hF_{h-1}}{1+h-uh}.
\]

The mixture `5F_1/24+5F_2/12+3F_3/8` has common denominator `∏_(h=1)^3(1−uh/(1+h))` and exact numerator

\[
 1-\frac56u+\frac3{16}u^2.
\]

Thus the nonzero-mode characteristic polynomial is `z²−5z/6+3/16`. Its power sums satisfy `t_r=(5/6)t_(r−1)−(3/16)t_(r−2)` with `t_0=2`, `t_1=5/6`. In particular

\[
 \boxed{\operatorname{Tr}(B_3^6)=-\frac{1633}{1492992}<0.}\tag{3}
\]

The original transfer-matrix construction independently gives the full ten-state characteristic polynomial `z⁸(z²−5z/6+3/16)`, confirming both the marginal calculation and the treatment of zero modes.

Every entrywise nonnegative matrix has nonnegative power traces. Therefore this isolated nonnegative stage profile has **no entrywise nonnegative isospectral realization**, even if additional zero eigenvalues are allowed. By continuity of the sixth trace as a polynomial in the weights, sufficiently small positive perturbations of the other three weights still have negative sixth trace. This rules out a simultaneous positive realization for arbitrary positive stage profiles, and in particular a single basis making every stage generator nonnegative. It does not rule out a realization specific to the decreasing harmonic matching weights, nor does it place any matching-profile zero inside the conjectured disk.

## 3. Prefix operators have an exact positive second-order structure

Define `P_a=∑_(i≤a)B_i`. This is the numerator operator for the cumulative prefix `Z_a=∑_(i≤a)X_i`. The established product law for the prefix gives

\[
 \mathbb E e^{uZ_a}
 =\prod_{h=1}^a\left(1-u\frac{h}{m-a+h}\right)^{-1}.
\]

The common denominator of the original transfer expression for this profile has one corresponding factor for every positive-population state in stages `i≤a`. The marginal cancels exactly the factors from stage `a`. Consequently the nonzero eigenvalues of `P_a`, counted with algebraic multiplicity, are precisely

\[
 \left\{\frac h{m-i+h}:1\le i<a,\quad1\le h\le i\right\}.
\]

This is a spectrum statement, not a claim that the various `P_a` are simultaneously diagonalizable. In particular, writing

\[
 Q_i=\sum_{h=1}^{i}\left(\frac h{m-i+h}\right)^2,
\]

one has `Tr(P_a²)=∑_(i<a)Q_i`. For `a≤b`, add `b−a` successive stages. Each cross term with `i≤a<j` has trace `G_i`, so

\[
 \boxed{\operatorname{Tr}(P_aP_b)
 =\sum_{i<a}Q_i+(b-a)\sum_{i\le a}G_i.}\tag{4}
\]

All entries of this prefix trace Gram matrix are nonnegative, and they are positive for `2≤a≤b`. Matching weights decrease, so their stage operator can be expressed as a nonnegative linear combination of these prefix operators. Equation (4) is a useful exact second-order structure, but it does not imply positivity of higher mixed words.

## Exact verification and scope

`stage_operator_algebra.py` independently constructs the original `K,T_i`, checks (1) and (2) exactly at the four-square, verifies (3) both from the original ten-state operator and the direct three-state marginal, and checks the prefix spectra and Gram formula (4). It also records the small four-square prefix cubic as a finite example only. No uniform positivity inference about its coefficients is made.

The isolated profile and negative ordered word delimit the scope of a possible positive-operator proof. The actual matching profile's all-power positivity or spectral-radius bound is still unproved here. No Lean or official checker run is asserted.
