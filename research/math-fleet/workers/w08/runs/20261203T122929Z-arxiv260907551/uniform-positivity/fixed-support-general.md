# Every radical is locally fixed on its constant-rank stratum

**Theorem.** Let a smooth Euclidean symmetric cubic field satisfy the fourth-order midpoint equation. On any open stratum where its support has constant dimension, the support and its orthogonal radical are locally fixed subspaces. The field is locally the pullback of a full-support solution in that dimension.

This completes the moving-support reduction in arbitrary dimension. A nonconstant full-support exceptional solution remains to be excluded to prove the midpoint conjecture. The proof here concerns the necessary quartic alone.

## Reduction to the oblique case

Use the radical-leaf ODE continuation, constant spectral norm and semisimplicity proof of `radical-leaf-transport.md`. In its notation, take any hypothetical nonzero shape $M=M_0$ on the Euclidean support space $W$. Its zero eigenspace $N=\ker M$ is semisimple, the complementary invariant space $E=\operatorname{im}M$ is nonzero, and $M|_E$ is invertible without real eigenvalues. We have $N\ne0$. Orthogonality of $N,E$ is unnecessary. The line's cubic/shape system exists for all real parameters; only its positive ray is used below. Write $F=E^\perp$, let $P$ be the projection onto $E$ along $N$, and put $J=P|_F$. Thus $P(f+v)=Jf+v$ for $f\in F,v\in E$. On $W$ we have the identities

$$M_t=M(I-tM)^{-1},\quad -tM_t=P+O(t^{-1}),\quad G_t=(I-tM)^{-2},\quad P_t(y)=|C_t(y,y)|^2=P_0(G_t y),$$

$$D_{M_t y}P_t(y)=5\langle C_t(y,y),M_t C_t(y,y)\rangle. \tag{1}$$

The two distinct uses of $P$ and $P_t$ denote the oblique linear projection and the scalar norm quartic respectively. With $K_y=C_t(y,\cdot)$, $k_y=C_t(y,y)$, and $A=C'_t$, the tangential vector equation is

$$2K_y A(y,y)-4 A(y,k_y)+4K_y^2 M_t y+10 K_y M_t k_y-4C_t(k_y,M_t y)=0. \tag{2}$$

## The bounded rescaled components and their limiting supports

Set $\tau=\log t$, $\delta=t^{-2}$, and $S_t(f+v)=f+t^2v$. The quadratic maps $q_t(x)=C_t(S_t x,S_t x)$ are bounded uniformly on the unit sphere since their squared norms are $P_0(G_t S_t x)$. In fact $G_t S_t\to R$ where $R f=(I-P)f\in N$ and $R v=(M|_E)^{-2}v\in E$. The map $R$ is invertible since $I-P:F\to N$ is an isomorphism. Write the four symmetric cubic blocks on $F\oplus E$ as

$$C_{FFF}=c,\qquad C_{FFE}=\delta b,\qquad C_{FEE}=\delta^2 d,\qquad C_{EEE}=\delta^2 h.$$

Here the lower-case letters denote *rescaled* tensors depending on $\tau$. All are bounded by polarization of $q_t$, using symmetry to put the available $E$ slots into the two input positions. For $v\in E$ let $b_v$ be the associated symmetric endomorphism of $F$, and for $f\in F$ let $d_f$ be its corresponding symmetric endomorphism of $E$. Write $d^*(v,v)\in F$ for the vector with pairing $\langle d^*(v,v),f\rangle=\langle d_f v,v\rangle$. Use the same notation for subsequential limits. On any convergent sequence of these rescaled components,

$$q_t(f+v)\longrightarrow q(f+v)=c(f,f)+2b_v f+d^*(v,v)+h(v,v),$$

where only the last summand is in $E$. This follows directly by expanding $C_t(f+t^2v,f+t^2v)$. The norm identity gives $|q(x)|^2=P_0(Rx)$, a quartic without constant directions since $C_0$ has full support. In coordinates $y=S_t x$ the directional operator for the shape $-tM_t$ acts on $|q_t|^2$ by direction $S_t^{-1}(-tM_t)S_t x\to v$. Here $M_t$ maps into $E$, so the potentially large scaling cancels on $E$ and the $F$-to-$E$ block tends to zero. The output contraction sees $-tM_t\to P$. Equation (1) therefore yields

$$D_v |q(f+v)|^2=5\langle q(f+v),Pq(f+v)\rangle. \tag{3}$$

Both $c$ on $F$ and $h$ on $E$ have full cubic support at every cluster point. For $c$, its squared norm is $P_0((I-P)f)$. If a nonzero $f$ were a constant direction of this polynomial, $n=(I-P)f\ne0$ would satisfy $C_0(n,N)=0$ by the fourth- and second-degree coefficients of translation along $n$. In particular $n\in\ker M$ and $C_0(n,n)=0$. The null-direction trace invariant of `radical-leaf-transport.md` gives $\|C_0(n,G_t\cdot)\|_{HS}^2$ constant, although it tends to zero as $G_t\to I-P$, which contradicts full support of $C_0$.

For $h$, let $z$ be in its radical. At $f=0$, set $g=d^*(v,v)$ and $u=h(v,v)$. Equation (3) reads

$$4(|g|^2+|u|^2)=5\langle u,Jg+u\rangle. \tag{4}$$

At $v+sz$ the vector $u$ is fixed, so (4) bounds the polynomial vector $d^*(v+sz,v+sz)$ independently of real $s$. Thus $d^*(v,z)=0$ for every $v$. At $f+sz$ the value of $q$ lies entirely in $F$ and equals $c(f,f)+2s b_z f$. Since $P$ maps into $E$, (3) gives $s\,\partial_s |c(f,f)+2s b_z f|^2=0$, hence $b_z f=0$. Now $q(f+v+sz)=q(f+v)$ identically. This contradicts absence of constant directions of $P_0\circ R$ unless $z=0$.

## Uniform control of the rescaled derivatives

Dots denote $\tau$ derivatives. The four corresponding components of $tA$ are

$$U=\dot c,\qquad \delta V=\delta(\dot b-2b),\qquad \delta^2 Z=\delta^2(\dot d-4d),\qquad \delta^2 T=\delta^2(\dot h-4h).$$

We claim that $U,V,Z,T$ are uniformly bounded for $t\ge 1$. If not, take a sequence $t\to\infty$ on which the largest norm $m$ among them tends to infinity, and pass to limits of the cubic blocks and of $(U,V,Z,T)/m$. Denote the normalized derivative limits by $u,\beta,\zeta,\eta$. At least one has unit norm. In (2) use $tA$ and $tM_t$ in place of $A,M_t$ (the equation is homogeneous in this simultaneous change), and divide the extracted block equations below by $m$. In every row the shape terms are bounded after the indicated scaling. For example $tM_t$ maps into $E$ and has bounded norm, and the $E$ components of $C_t(v,\cdot)$ are $O(\delta^2)$ for $v\in E$. The derivative terms are linear, so taking limits preserves each equation. Put $k=c(f,f)$, $L_f=c(f,\cdot)$.

| Evaluation in (2) | Output and divisor before $m$ | Surviving derivative equation after earlier rows |
|---|---|---|
| $y=f$ | $F$, divisor $1$ | $2L_f u(f,f)-4u(f,k)=0$ |
| $y=f$ | $E$, divisor $\delta$ | $\langle\beta_v f,k\rangle=0$ for every $v\in E$ |
| coefficient of $s$ at $y=f+sv$ | $F$, divisor $\delta$ | $L_f\beta_v f-\beta_v k=0$ |
| coefficient of $s$ at $y=f+sv$ | $E$, divisor $\delta^2$ | $\zeta_k v=0$ |
| $y=v$ | $E$, divisor $\delta^4$ | $2h(v,\eta(v,v))-4\eta(v,h(v,v))=0$ |

Here are the derivative projections behind the table. The two differentiated-cubic terms, up to the common coefficients 2 and $-4$, are $K_f(tA)(f,f)$ and $(tA)(f,k_f)$ at $f$, and their linear coefficients at $f+sv$ are

$$K_v(tA)(f,f)+2K_f(tA)(f,v),\qquad (tA)(v,k_f)+2(tA)(f,C_t(f,v)).$$

The block sizes give the table immediately upon making the substitutions $u=0$, then $\beta=0$ as justified below. In the fourth row all terms involving the one-$E$ derivative or the zero-$E$ derivative disappear after these substitutions. The only remaining term is $-4\zeta_k v$. In the final row $k_v=\delta^2(d^*(v,v)+h(v,v))$. The $E$ output of $C_t(v,w)$ is $\delta^2(d_{w_F}v+h(v,w_E))$, so upon $\zeta=0$ precisely the two displayed $\eta$ terms remain. Direct use of the same block sizes bounds each of the last three, shape-dependent summands in (2) in every row; in the final row they are all $O(\delta^4)$ in the $E$ output, even though one intermediate $F$ output can be $O(\delta^3)$.

The transverse injectivity lemma in `radical-leaf-transport.md` and full support of $c$ give $u=0$ at the first row. For the next two rows, write $S=\beta_v$, a self-adjoint operator. The relation $L_f Sf=S c(f,f)$ means that nonzero coefficients $c_{ijl}$ in an eigenbasis of $S$ satisfy $s_i+s_j=2s_l$. Symmetry then forces all three eigenvalues equal. On each eigenspace of eigenvalue $s$, the equation $\langle Sf,k\rangle=0$ gives $s c(f,f,f)=0$. Since $c$ has full support and no products between distinct eigenspaces, $s=0$ on every nonzero eigenspace. Therefore $\beta=0$. Because the vectors $k$ span $F$, the fourth row now gives $\zeta=0$. Full support of $h$ and the transverse injectivity lemma applied on $E$ give $\eta=0$ in the last row. This contradicts the normalization and proves the claimed derivative bounds.

## The bounded limiting flow

Translate $\tau$ by any sequence tending to $+\infty$. The rescaled components are uniformly bounded and Lipschitz by the preceding step. By the compactness theorem for equicontinuous functions and a diagonal subsequence they converge uniformly on all compact translated intervals to a bounded complete Lipschitz trajectory $(c,b,d,h)$ on $\mathbb R$. The derivatives converge weakly as distributions to the derivatives of the limits, and are bounded in $L^\infty$ locally. The rescaled equations extracted from (2) pass to this limit, since they are linear in the derivatives and their coefficients converge uniformly on each compact interval. Higher-order errors with an extra $\delta$ or $t^{-1}$ vanish uniformly. Equations without derivatives, in particular (3), hold pointwise. Every state of this trajectory is a cluster point as above, so $c,h$ have full support.

The first row, now *without* division by $m$, gives $2L_f \dot c(f,f)-4\dot c(f,k)=0$; the $F$ shape terms at $f$ tend to zero since $tM_t f\in E$ and $C_t(f,E)=O(\delta)$. Thus $c$ is constant. In the $E$ projection at $f$, after division by $\delta$, the limiting shape terms vanish: the $E$ output of $K_f^2(tM_t f)$, $K_f(tM_t k_f)$ and $C_t(k_f,tM_t f)$ is $O(\delta^2)$. We obtain

$$\langle(\dot b_v-2b_v)f,k\rangle=0. \tag{5}$$

The $F$ coefficient linear in $s$ at $y=f+sv$, divided by $\delta$, gives

$$L_f(\dot b_v-3b_v)f-(\dot b_v-3b_v)k=0. \tag{6}$$

Indeed the derivative terms give $4L_f(\dot b_v-2b_v)f-4(\dot b_v-2b_v)k$, once $\dot c=0$. The three shape terms in order give $-4L_f b_v f,0,4b_v k$, using $t M_t v\to-v$. Let $\mathcal U$ and $\mathcal V$ be the kernels on self-adjoint endomorphisms of the linear equations $\langle Sf,k\rangle=0$ and $L_f Sf-S k=0$, respectively. They are fixed spaces since $c$ is constant, and their intersection is zero by the eigenbasis argument above. Subtracting (5) and (6) in their membership form puts $b_v$ in $\mathcal U\oplus\mathcal V$. Its $\mathcal U$ component obeys $\dot b_{v,\mathcal U}=3b_{v,\mathcal U}$ and its $\mathcal V$ component obeys $\dot b_{v,\mathcal V}=2b_{v,\mathcal V}$ almost everywhere. Boundedness on the positive half of this trajectory forces $b_v=0$ and hence $b=0$ throughout.

Finally take the $E$ part of the same linear-in-$s$ coefficient, divided by $\delta^2$. With $\dot c=b=\dot b=0$, its five terms in order are

$$0,\qquad -4(\dot d_k-4d_k)v,\qquad 0,\qquad -10h(v,Jk),\qquad 4d_kv.$$

For the fourth term the surviving factor is $C_t(v,tM_t k_f)_E/\delta^2\to-h(v,Jk)$. The fifth uses $C_t(k_f,tM_t v)_E/\delta^2\to-d_kv$. The third has only products of two one-$E$ blocks or terms with an extra power of $\delta$ in this projection. Since $k=c(f,f)$ spans $F$, we have

$$\dot d_z v=5d_z v-\tfrac52 h(v,Jz)\qquad(z\in F,\ v\in E).$$

At any fixed $v\in E$, let $g=d^*(v,v)$ and $u=h(v,v)$. The last equation says $\dot g=5g-\frac52 J^T u$. Using (4) gives the scalar identity

$$\frac d{d\tau}|g|^2=10|g|^2-5\langle u,Jg\rangle=6|g|^2+|u|^2.$$

It holds almost everywhere along the bounded Lipschitz trajectory. If $|g|^2$ were positive at any time, it would grow at least exponentially thereafter; therefore $g=0$. The identity and continuity also force $u=0$ at every time. This holds for all $v$, contradicting the full support of $h$ on the nonzero space $E$.

Thus no nonzero shape survives. Together with the previously established parallelism of the support along the radical directions, vanishing of all shape maps makes the orthogonal support projector locally constant on the stratum. The fixed-support transverse lemma then implies that $K$ is independent of radical coordinates, proving the theorem.
