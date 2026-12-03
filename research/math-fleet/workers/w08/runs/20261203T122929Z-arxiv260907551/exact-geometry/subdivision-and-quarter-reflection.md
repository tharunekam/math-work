# Exact two-step relation and the first off-midpoint obstruction

Write $M_\pm(x,y)$ for the local affine geodesic midpoints of $D\pm K$. All pairs and increments below lie in a sufficiently small convex coordinate neighborhood, shrunk so both local exponential maps are invertible and the velocity bounds in the statement hold.

## An exact reformulation using only the positive connection

Let $F_x(u)$ be the second increment of the positive geodesic whose first increment is $u$. In more detail, with $e_x(v)=\exp_x^+(v)-x$,
\[
F_x(u)=e_x(2e_x^{-1}(u))-u .
\]
Thus $M_+(x,x+u+F_x(u))=x+u$. Define the minus successor $F_x^-$ identically for the minus connection. The inverse functions here and below are all local germs in the increment variable at zero, with $x$ held fixed. All successors have linear part the identity. The exact midpoint condition is equivalent to
\[
F_x^-=F_x^{-1}.
\tag{1}
\]
Indeed, for the above chord the minus midpoint has to be $x+F_x(u)$, so its second increment is $u$. The converse applies to every local chord since $u\mapsto u+F_x(u)$ has derivative $2I$ at zero.

There is an intrinsic four-step test for (1) that uses only $F$. Set $G_x=F_x^{-1}$, and start from any sufficiently small $(x_0,a_0)$. Recursively put $x_{i+1}=x_i+a_i$, $a_{i+1}=G_{x_i}(a_i)$. The test is
\[
G_{x_0}(a_0+a_1)=a_2+a_3.
\tag{2}
\]
Necessity follows by grouping four equal time steps of the minus geodesic into two double steps. Sufficiency holds for a smooth local successor. In fact, a smooth map $G_x(u)=u+A_x(u,u)+O(|u|^3)$ with a smooth symmetric bilinear $A_x$, satisfying (2), is the successor of the ODE $z''=A_z(z',z')$.

Here is the justification. For a chosen short chord from $p$ to $q$, define its midpoint by solving $a+G_p(a)=q-p$. Repeat on the two children. All successive mesh increments at each dyadic level form one orbit of the increment recurrence for $G$. To see the induction, halve the very first coarse increment by the local inverse of $a\mapsto a+G_p(a)$, then run the fine recurrence. By (2), the sums of consecutive pairs of its steps follow precisely the coarse recurrence starting with the chosen first coarse increment. The dyadic vertices agree and the halves agree by uniqueness. Equivalently one may apply this reasoning locally on each two adjacent coarse intervals. Restrict to a fixed ball around the original chord. A child displacement has norm at most $\tfrac12 H+O(H^2)$ when its parent has norm at most $H$, uniformly there. Starting small enough gives a geometric bound on the largest displacement $H_n$ on level $n$. Iterating the sharper estimate $2H_{n+1}\le H_n(1+O(H_n))$ gives $H_n\le C2^{-n}|q-p|$. The geometric bound on intermediate vertex changes keeps all these constructions inside the ball.

For mesh spacing $\delta=2^{-n}$, write $v_i=a_i/\delta$. These velocities are uniformly bounded. They satisfy
\[
v_{i+1}=v_i+\delta A_{x_i}(v_i,v_i)+O(\delta^2).
\]
The position polygons converge uniformly by the nested construction, and the linearly interpolated velocities are uniformly bounded and equi-Lipschitz (extend the final segment velocity constantly over the final mesh interval). On a convergent subsequence their limit is the derivative of the position limit, by integrating the piecewise constant velocities. Summing the last displayed recurrence shows this derivative solves $v'=A_z(v,v)$. The chosen midpoint is therefore the true small-branch geodesic midpoint. The position and velocity bounds both decrease with the chord, ensuring use of the locally unique branch. This proves the sufficiency assertion.

For $F_x$ defined by the actual positive connection, $F_x(u)=u-K_x(u,u)+O(|u|^3)$. Thus its inverse $G_x$ has precisely $A_x=K_x$, the acceleration of the negative connection. In particular (2) is a single nonlinear all-center condition equivalent to exact midpoint invariance. It introduces neither a flatness condition nor a relation between Jacobi operators on different paths. Simply reversing a four-step list of positive increments would require additional translation identities, because the base points in the recurrence change.

## The quarter discrepancy is exactly a translation difference

Set $M=M_+$, $H(x,d)=M(x,x+d)-x-d/2$, and write $m=M(x,y)$, $d=y-m$, $n=x+y-m=x+d$. Let $\gamma,\eta$ respectively be the positive and negative geodesics on $[0,1]$ from $x$ to $y$. Exact midpoint invariance applied to the subarcs gives
\[
\begin{aligned}
\eta(1/4)+\gamma(3/4)-x-y
 &=x+n-M(x,n)+M(m,y)-x-y\\
 &=H(m,d)-H(x,d).
\tag{3}
\end{aligned}
\]
In particular a reflected quarter point requires the positive midpoint displacement for the *same displacement* $d$ to be invariant under the translation $m-x$. The initial midpoint hypothesis gives equal displacements for the two half-edges of opposite signs, but (3) compares positive displacements at two base points.

For $y=x+\epsilon h$, smooth parameter dependence and the zero-velocity linearization give $H(x,d)=K_x(d,d)/8+O(|d|^3)$, also after one spatial derivative on compact subsets. In (3), $m-x=\epsilon h/2+O(\epsilon^2)$ and $d=\epsilon h/2+O(\epsilon^2)$. Thus
\[
\eta(1/4)+\gamma(3/4)-x-y
 =\frac{\epsilon^3}{64}(D_hK)_x(h,h)+O(\epsilon^4).
\tag{4}
\]

The full time-dependent leading defect is available even without midpoint invariance. With $q=K_x(h,h)$, $b=(D_hK)_x(h,h)$, $r=K_x(h,q)$, the positive boundary solution is
\[
\gamma(t)=x+t\epsilon h+\epsilon^2\frac{t(1-t)}2q
 +\epsilon^3\left[\frac{t-t^3}6 b
 +\frac{t(1-t)(1-2t)}6 r\right]+O(\epsilon^4).
\]
This follows by twice integrating the zero-endpoint coefficient equations: the second-order acceleration is $-q$ and the third-order acceleration is $-t b-(1-2t)r$. For the opposite connection $q,b$ reverse sign and $r$ keeps its sign. Hence
\[
\eta(t)+\gamma(1-t)-x-y
 =\epsilon^3\frac{t(1-t)(1-2t)}6 (D_hK)_x(h,h)+O(\epsilon^4).
\tag{5}
\]
All remainders follow from smooth local dependence on endpoints. The polynomial is zero at $t=1/2$, as it must be, and gives the same coefficient as (3) at $1/4$.

## What would suffice for rigidity

* For any single fixed $t\in(0,1)\setminus\{1/2\}$, a reflected-point error $o(\epsilon^3)$ in (5) for every $x,h$ proves spatial constancy directly. It gives $b(h)=0$ for every $h$. With $C(u,v,w)=\langle K(u,v),w\rangle$, differentiate the zero polynomial $(D_hC)(h,h,h)$ in direction $a$. Its derivative is $(D_a C)(h,h,h)+3\langle b(h),a\rangle$. Thus $(D_a C)(h,h,h)=0$, which polarizes to $DC=0$.
* A weaker scalar test also suffices in the original midpoint problem. For example, assume at every $x,h$ that the squared Euclidean lengths of the first negative quarter-edge and last positive quarter-edge agree to $o(\epsilon^4)$. Their difference equals the dot product of (4) and the sum of those two displacements. The sum is $\epsilon h/2+O(\epsilon^2)$, so the coefficient at degree four is $(D_h C)(h,h,h)/128$. This yields the Euclidean Killing equation, which together with the known quartic midpoint obstruction implies spatial constancy by the proof in `../support/killing-rigidity.md`.

The inverse coherence equation (2) has not here been shown to imply this scalar improvement, vector improvement, or Killing equation. In particular (3) alone does not justify recursive reflection: its right-hand side is the very quantity to be controlled.
