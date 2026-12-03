# A spectral injectivity criterion for the full quartic symbol

Let $K$ be a real Euclidean symmetric cubic, $k(h)=K(h,h)$, $L_h=K(h,\cdot)$, and complexify bilinearly. Assume:

1. The complex quadrics $k_i$ have no common nonzero zero.
2. The affine idempotent scheme $k(e)=e$ is reduced, equivalently $2L_e-I$ is invertible at every idempotent.
3. At every nonzero complex idempotent $e$, the operators $2L_e+I$ and $5L_e-I$ are invertible.

Then the pointwise quartic map $B\mapsto E_K(B)$ is injective. No restriction on dimension or on the directions of the candidate first derivative is imposed. Moreover the joint frozen linearized fourth and sixth chord tests on $K+\epsilon B_x$ are injective under just 1 and 2. The latter assertion concerns affine first variations at a constant background; the full sixth-order equation for an actual smooth field also includes higher jets.

## The idempotent ideal and degree control

Let $I=(k_i-h_i)$ in $\mathbb C[h]$. Conditions 1 and 2 make this the vanishing ideal of the finite idempotent set. Every degree-at-most-$d$ polynomial in $I$ can be written as a combination of $k_i-h_i$ with coefficient degrees at most $d-2$. To see the degree assertion, homogenize using a new variable $t$. The homogeneous ideal $(k_i-th_i)$ is saturated with respect to $t$: the $n+1$ homogeneous polynomials $t,k_1-th_1,\ldots,k_n-th_n$ have only the common origin and form a regular sequence in the polynomial ring, also after permuting them. Thus $t$ is regular modulo $(k_i-th_i)$. Homogenization of any affine ideal representation yields a representation of a power of $t$ times the degree-$d$ homogenization; cancel that power in the ideal and dehomogenize.

In particular, a homogeneous quadratic in $I$ is zero, since only constant multipliers are available and the linear terms force them to vanish. A homogeneous cubic in $I$ has the form $\langle Mh,k(h)\rangle$ with $M$ skew: the linear terms first kill all constant multipliers, and the quadratic terms force the linear multipliers to satisfy $\langle Mh,h\rangle=0$. The representing matrices can be chosen linear in an external parameter by taking solutions on a basis.

## Vanishing on idempotents

Suppose $E_K(B)=0$, and write $b(h)=B_h(h,h)$ and $p_w(h)=\langle B_w(h,h),h\rangle$. Substitution of an idempotent gives $(2L_e+I)b(e)=0$. Condition 3 implies $b(e)=0$. Differentiating $\langle E_K(B)(h),h\rangle=0$ in the velocity variable at $e$ then gives $10p_{L_e w}(e)-2p_w(e)=0$, so condition 3 gives $p_w(e)=0$ for all $w$. All polynomials here vanish automatically at zero. The ensuing algebra only needs these two sets of vanishings and conditions 1 and 2.

For the stated frozen fourth/sixth linearization they hold even without condition 3. Evaluation of the linear sixth tensor at an idempotent gives $b(e)$ under the fourth test, by the rooted-tensor identity in the sixth-order note. The tilted-eigenvector test from the polynomial-rigidity note then proves $p_w(e)=0$. More explicitly, the real polynomial identities extend to complex velocities, and the affine constant-background ODE has holomorphic complex coefficients. The functional $p:w\mapsto p_w(e)$ satisfies $pL_e=p/5$. For arbitrary complex $w$ apply $p$ to the tilt Jacobi equation $j_{ss}+(2L_e-I)j_s=0$ with $j(\pm a)=\pm a w$. The scalar projection has exactly the $3/5$ drift and endpoint data $p(w)$ in the tilted calculation. In the projected mixed equation the other forcing, from $B_e(e,j_s)$ paired with $e$, vanishes by $b(e)=0$. This reproduces the nonzero $-7a^6p(w)/22500$ coefficient without diagonalizing $L_e$, even at a bilinearly isotropic eigenvector.

## Orthogonal action and alternating tensor

Since $p_w$ is a homogeneous cubic in $I$, the preceding degree control supplies a skew operator $A_w$ with $B_w=A_w\cdot K$, choosing $A_w$ linearly in $w$. Indeed the cubic of $A_w\cdot K$ is $-3\langle k(h),A_wh\rangle$. At an idempotent,

    0 = b(e) = (I−2L_e) A_e e.

Condition 2 gives $A_e e=0$. Each component of $A_hh$ is homogeneous quadratic and vanishes on all idempotents, hence is zero. Thus $A_hw=-A_wh$, and skew-adjointness of each $A_h$ makes the underlying three-index tensor alternating. Now

    b(h) = A_h k(h),         p_w(h) = −3 ⟨A_h k(h),w⟩.

## The remaining vector identity

Substituting $B_w=A_w\cdot K$ and the alternating identities into the vector quartic gives

    A_h L_h k(h) = 4 L_h A_h k(h).

For instance the $2K(h,b)$ term is $2L_h A_hk$, $5B_k(h,h)$ is $10L_h A_hk$, and $-4B_h(h,k)$ is $-4A_hL_hk+4L_hA_hk$. Differentiate at $h=e$ in direction $w$ and use $k(e)=e$, $dk(e)=2L_e$, and $A_we=-A_ew$. The resulting matrix identity is

    [A_e(L_e+I)−4L_e A_e](2L_e−I) = 0.

Cancel the second factor by condition 2. Taking the bilinear transpose of the remaining identity gives $(L_e+I)A_e=4A_eL_e$ as well; solving the pair gives $3A_eL_e=A_e=3L_eA_e$. The components of $3A_hL_h-A_h$ are degree at most two and vanish at every idempotent. Their representations in $I$ have constant multipliers. Comparison of the linear term $-A_h$ uniquely prescribes that combination, so

    3A_h L_h − A_h = A_{k(h)−h}.

Apply this identity to $h$. It gives $3A_h k=A_kh=-A_hk$, hence $A_hk=0$. Therefore every $p_w(h)$ is zero, and polarization gives $B=0$.
