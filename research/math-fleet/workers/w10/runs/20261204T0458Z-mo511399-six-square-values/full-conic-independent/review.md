# All regular sections on the companion conic at k=1/2

For the five-input Sadowski family, I verified the finite calculation ruling out additional square inputs in the coordinate ring of the companion conic. The square inputs there are the constants $-1,0$, the two affine base sections $u,t$, the companion sections $r,-A-r$, and the quintic already present over the base. This classification permits additional inputs on individual integer specializations and rational functions with finite poles.

## Degree and finite support

The two poles of the coordinate $v=b$ are conjugate over $\mathbb Q(\sqrt{33})$. A nonconstant rational-valued coordinate-ring section has equal positive pole order $d$ at these poles. At either pole the three factors of the cubic have orders $-d,-(d+1),-(d+2)$, so $d$ is odd. Use the previously verified square-root-cover argument on this rational conic. The preimages of the eight exceptional base places have cardinality at most 16. The upper and lower bounds on the sum of the heights of the four unit-equation quotients give $2d\le4(16-2)=56$, so $d\le27$. The cases of degree zero and one follow from the separately reviewed affine and fixed-twist classification.

I independently parametrized the conic by the line $r=-1+(7+1/z)(v-1)$. This gives $v=N_v/D$ and $c=N_c/D^2$, with integer-local coefficients recorded in input-replay.json. The numerator of $v-a$ has degree two for every collision base value $a=1,0,-5,4,3$. Their eight distinct rational irreducible factors are coprime to the irreducible infinity quadratic $D$. Thus this chart's own parameter infinity is outside the collision set and the finite root allocations include all odd zeros. At a smooth point above a candidate collision value, an odd zero must occur in exactly two factors. Requiring each squarefree factor to have even degree gives 64 assignments. I reconstructed them over the rationals and matched every recorded mask after reduction modulo 43.

## Scalars at the infinity divisor

Write a regular candidate as $R=N/D^d$. For a fixed allocation let the three monic squarefree factors be $A,B,C$. Then for nonzero rational multipliers $\lambda,s,t$ and rational polynomials $f,g,h$,
$$
D^d+N=\lambda Af^2,\qquad
D^{d+1}+N_vN=\lambda sBg^2,\qquad
D^{d+2}+N_cN=\lambda tCh^2.
$$
The functions $f,g,h$ are units at the infinity quadratic. In its residue field $L=\mathbb Q(\sqrt{33})$, the ratios $\theta_1=N_vA/B$ and $\theta_2=N_cA/C$ therefore lie respectively in $sL^{\times2}$ and $tL^{\times2}$. The kernel of $\mathbb Q^\times/\mathbb Q^{\times2}\to L^\times/L^{\times2}$ is $\{1,33\}$, since a rational value of $(a+b\sqrt{33})^2$ requires $ab=0$. For each ratio the only possible rational squareclasses are a pair differing by 33.

The prime 43 is inert and unramified in $L$. Both ratios are 43-units. Each admissible scalar has even valuation at 43, so it can be divided by a rational square to become a 43-unit. Its residue can be normalized to precisely 1 or 2 by a further unit square. The two possible rational classes map to different classes of $\mathbb F_{43}^{\times}$, since 33 is a nonsquare there. This distinction uses scalars in the base field; both scalars themselves acquire square roots in the quadratic residue field.

## Independent modular calculation

The original calculation uses polynomials modulo powers of $D$ and eliminates $g,h$ before forming its matrix. I instead expanded at one root $z_0=27+17\sqrt{33}$ in $\mathbb F_{43^2}$, with local parameter $y=z-z_0$, and formed a system in all three polynomials $f,g,h$, with unknown coefficients in $\mathbb F_{43}$. Each coefficient in the quadratic field supplies two scalar rows.

Choose local square roots $S_1^2=N_vA/(sB)$ and $S_2^2=N_cA/(tC)$. Define $U=sBS_1/(N_v-D)$ and $V=tCS_2/(N_c-D^2)$. Reduction of the two exact identities requires
$$
S_1f-g=O(y^d),\qquad S_2f-h=O(y^d),\qquad
U(S_1f-g)-V(S_2f-h)=O(y^{2d}).
$$
For the last identity multiply by $2f$ and use the two difference-of-squares constraints. The common term $D^d/\lambda$ cancels; the remaining terms contain the squares of the two order-$d$ errors. The function $f$ is a unit locally. I computed the power series by ordinary multiplication, division and coefficient matching. For the $f$ block in the last constraint one can use $US_1-VS_2=N_vA/(N_v-D)-N_cA/(N_c-D^2)$ directly.

A rational candidate gives a rational local Hensel root modulo powers of $D$, unique up to sign. Its coefficients are integral at 43: the seed lies in the unramified quadratic integer ring locally, the leading coefficient of $D$ is a 43-unit, and every subsequent quadratic lift divides by a unit. Changing signs only changes the signs of the corresponding unknowns $g,h$. Hence the modular systems bound characteristic-zero nullities for the represented rational scalar classes. This uses the rank of a matrix and does not require the original rational section to remain integral coefficientwise before multiplying its homogeneous coordinates by a scalar.

All 3,328 systems agree in nullity with the recorded results. Exactly one has nullity one, at $d=5$, allocation 11 and $s=t=2$. The remaining 3,327 have full column rank. Independently substituting the known quintic gives the same allocation and leading coefficients $248072349,14540528673,591081893325$ for the three cleared factors; the two ratios lie in the nonsquare scalar class modulo 43. The kernel-of-squareclasses argument identifies its rational scalar classes uniquely. After choosing the same representatives and signs as for the known solution, the rational nullspace is at most one-dimensional. The remaining multiplier is fixed up to the harmless common square rescaling of $f,g,h$ by
$$
\lambda(N_vAf^2-sBg^2)=(N_v-D)D^d.
$$
Thus the unique line gives exactly the known quintic input.

The check uses input 55a1938a99790dc96120c15fece588f2559a156e62ea9ebe0071dc3dead68fcb and compares to the result table 866486a3a2ca00518fa7dabb42b40546a2ddee7a9fef588a9cf156eebe47cc7e. Running input_audit.py and hermite.py reproduces the two independent receipts from these files. This is an exact finite-field verification and a characteristic-zero argument. No Lean verification is asserted.
