# The local signed zeroth-moment identity at every late terminal shelf

Suppose the ordinary Euler-ratio distribution $G$ has a finite positive derivative $d$ at $x\in(0,1)$. Put $C=xe^\gamma d$, $R_n=\phi(n)/n$, $s=T_n=1/(R_n-x)>0$, $z=\log s$, $h_n=\log n/z$, and $V_0(n)=s/(n z^2)$. Use squarefree labels, $P^+(n)\le s$ for original parents and the registered enlargement $P^+(n)\le Q_n+s$, $Q_n=1+xs$, for the continuous sum. Fix the original lower time cutoff $T_0>1$ sufficiently large. Let $\theta=4/7$, $a=1/(2-\theta)=7/10$.

Take any $L\to\infty$ and the individual terminal shelf $L<\log t\le2L$. Write $D_L^0$ for the actual zeroth moment of all ordered short prime children on this shelf, and $J_L^0$ for the continuous short zeroth moment on the **same** shelf, regardless of ordering of the real candidate as in the registered full model. In both use the exact positive offset $w=q-Q_n$, the upper cutoff $w<s^\theta$, lower cutoff $\eta_n=a_x/[e_n\log(4ns)]$, $e_n=n/s$, and $t=sq/w$; take $s>T_0$. The continuous child weight is $t/[nq(\log t)^2]\,dq/\log q$. For a derivative candidate use the arithmetic constant of [real-successor-prime-excess.md](../real-successor-prime-excess.md). The following is an additive $o(1)$ formula, with no division by the growing cumulative mass:
$$
 D_L^0\longrightarrow aC\log2,\qquad
 D_L^0-J_L^0=
 \sum_{\substack{n\ {\rm sf},\,P^+(n)\le s\\s>T_0}}V_0(n)
 \left[\min\left\{a,{z\over L},{1\over1+h_n}\right\}
                         -{z\over2L}\right]_+
 +o(1).                                                        \tag{1}
$$
Hence $\liminf (D_L^0-J_L^0)\ge0$. The original full comparison includes real times beyond each upper horizon. Formula (1) evaluates its specified matched subintegral.

For fixed $H\ge1$ let $\mathcal B(v,H)$ be all original eligible parents with $v<z\le2v$ and $h_n\le H$. Use the later, explicit shelf $L=2(H+1)v$. Then
$$
 D_L^0-J_L^0\ \ge\
 {1\over4(H+1)}\sum_{n\in\mathcal B(v,H)}V_0(n)-o(1).
 \tag{2}
$$
If this local signed difference tends to zero on all late shelves, then on every late parent shelf the fraction of raw mass carried by $h_n\le H$ tends to zero for every fixed $H$. Since the total parent mass there tends to $C\log2$, all fixed positive height moments of the parents tend to infinity on these individual shelves. This last statement is an alternative conditional on vanishing signed excess.

## Marginal time law and the geometry of the matched model

The earlier sharp reciprocal-defect law, also recorded in real-successor-prime-excess.md, states
$$
 B(v)=\sum_{T_0<T_n\le e^v,\ P^+(n)\le T_n}T_n/n\sim (C/2)v^2 .
$$
Partial summation against $v^{-2}$ gives $\sum_{cL<z\le d'L}V_0(n)\to C\log(d'/c)$ for fixed $0<c<d'<\infty$. Thus the measures in $z/L$ converge on compact subintervals of $(0,\infty)$ to $C\,dy/y$. Parent shells with $v<z\le 2v$ have uniformly bounded raw mass for $v\ge1$, after including the finitely many bounded cases. The previously established boundary comparison in [scalar-height-successor-balance-and-barrier.md](scalar-height-successor-balance-and-barrier.md) gives absolute finiteness of all enlarged parents with $c_x s\le P^+(n)\le C_x s$ for fixed positive constants; it follows by deleting that prime, whose harmonic sum costs $O(1/\log s)$, then summing the $O(1/\log s)$ raw weight on an ordinary-time dyad. This handles enlarged/original and ordering differences below: on fixed or small $s$ one retains the moving terminal-window factor, and the tail of this finite measure is arbitrarily small.

Set $u=z/\log t$. An exact change of variable for the real candidate gives the ratio of its zeroth moment to $V_0(n)$ as
$$
 {z\over\log q}{q\over Q_n}\,du .
$$
The orientation is increasing in $w$. For $0<w\le s^\theta$ this factor is $1+O_x(1/z+s^{\theta-1})$, uniformly since $q=Q_n+w\sim xs$. The upper short endpoint gives $u=a+O_x(1/z)$. At the exact lower arithmetic endpoint it is
$$
 u_{\min}=\left[1+h_n+O_x((\log z+\log(2+h_n))/z)\right]^{-1}
          ={1\over1+h_n}+o_x(1)
$$
uniformly for large $s$, as in the earlier scalar note; here the derivative separation $n\log(2n)\gg_x s$ gives $h_n\ge1-o(1)$ uniformly. In particular eventually $u_{\min}<a$. For small $s$ use the actual nonnegative interval if nonempty. The exact time condition is $z/(2L)\le u<z/L$, up to reversal of the original open/closed endpoints. In Lebesgue $du$, these endpoints are null.

Let $\widetilde J_L^0$ use $0<w<s^\theta$ without the lower arithmetic cutoff only for this auxiliary comparison. For $z/L$ in any fixed compact subinterval, integration of the bounded density above yields
$$
 \widetilde J_L^0=\sum_n V_0(n)\,[\min(a,z/L)-z/(2L)]_++o(1)
$$
with both sides first restricted to that compact range. The analogous formula for $\widetilde J_L^0-J_L^0$ inserts the additional term $1/(1+h_n)$ in the minimum. Approximation errors in the endpoints are bounded by the uniform $o(1)$ per raw parent; the compact range has $O(1)$ total raw mass. Parents with $z>2L$ are absent exactly since $t>s$ on the short range. For $0<z<\epsilon L$ both densities and brackets contribute $O_x(\sum_n V_0(n)z/L)=O_x(\epsilon)+o(1)$ by dyadically summing the bounded $z$-shells toward zero. The same bound applies for any fixed finitely many initial parents individually with contribution $O(1/L)$. For the enlarged boundary the entire summand is bounded by a fixed multiple of $V_0(n)$, and tends to zero for fixed $n$; absolute finiteness and dominated convergence remove the boundary. Sending $\epsilon\downarrow0$ proves the full formulas. The limiting marginal law gives
$$
 \widetilde J_L^0\to C\int_0^\infty[\min(a,y)-y/2]_+\,dy/y
                 =aC\log2
$$
by integrating $\int_0^a1_{\{u\le y\le2u\}}\,du$ first in $y$.

## Actual long children on one shelf

Every sufficiently late actual eligible incoming child has a unique largest prime, has its parent in the enlarged set, and satisfies the arithmetic lower endpoint under the derivative hypothesis; these are the exact incoming facts in the prior real-centre note. A bounded-time parent gives only finitely many eligible prime children, since $q\le Q_n+s$ follows from $q\le t$. Separate the long transitions $s^\theta\le w\le s$. Then $q\asymp_x s$, and the exact $u$ range is $[a+O_x(1/z),1+O_x(1/z)]$. It follows that parents contributing to this shelf satisfy $(a-o(1))L\le z\le(2+o(1))L$, so their raw mass is $O(1)$.

The earlier long-prime comparison is uniform on such a shelf with additive error $o(1)$ after summing its parents. For clarity, subdivide $w\in[s^\theta,s]$ into fixed-ratio $1+\delta$ bins. The time condition cuts out an interval in $w$ since $t=s(1+Q_n/w)$ decreases strictly. In each complete bin the weight $t/[nq(\log t)^2]$ varies by relative $O_x(\delta)+o(1)$. The prime number theorem on intervals of lengths $s^{17/30+\epsilon}$ (Guth–Maynard; choose $17/30+\epsilon<4/7$) gives counts asymptotic to the real $dq/\log q$ measure uniformly in these bins for fixed $\delta>0$. Any of at most two partially clipped bins and the endpoints of the initial $w$ range cost $O_{\delta,x}(V_0(n)/z)$ per parent by Brun–Titchmarsh on a containing full bin; exact prime equalities may be included or excluded here. Uniformity of the PNT errors under summation follows from positivity and the $O_x(V_0(n))$ total modeled weight across the full range. Send $L\to\infty$ then $\delta\downarrow0$. Ordering is automatic off $P^+(n)\ge c_xs$ for fixed sufficiently small $c_x$; the exceptional finite raw measure above contributes $o(1)$ because this parent range tends to infinity and all actual/model long costs are $O_x(V_0(n))$.

In the continuous long range the density $(z/\log q)(q/Q_n)$ is $1+O_x(1/z)$ for $w\le s/z$ and bounded everywhere. The part $w>s/z$ has $u$-length $O_x(\log z/z)$. Endpoint approximation and the marginal time law therefore give the limiting long mass
$$
 C\int_0^\infty\int_a^1 1_{\{u\le y\le2u\}}\,du\,dy/y=(1-a)C\log2.
$$
The total original incoming shelf tends to $C\log2$. Subtracting yields the first limit in (1), and comparison with $\widetilde J_L^0$ gives its second assertion. For (2), every selected parent has $z/L\le1/(1+H)\le1/(1+h_n)$ and $z/L\le1/2<a$. Its bracket is $z/(2L)\ge1/[4(H+1)]$. All other summands are nonnegative. This proves the assertion and the height-escape alternative.

The centre-averaged law gives a separate comparison. When both the true and real lower arithmetic cutoff are imposed with the same bounded positive coefficient over nearby centres, the matching short integrals have equal averaged limits; low heights fail that cutoff. Formula (1) instead uses the candidate at which every true child passes. The local positive expression in (1) is consistent with that averaged equality.
