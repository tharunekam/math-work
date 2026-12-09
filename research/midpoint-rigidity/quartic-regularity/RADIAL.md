# Rigidity at a radial cubic

Let $e$ be a unit vector in a Euclidean space of dimension at least two and let $E=e^\perp$. Suppose the value of the cubic at *one* point is a nonzero multiple of the symmetric form
$$
C(e,u,v)=\langle u,v\rangle\quad(u,v\in E),\qquad
C(e,e,V)=0,\qquad C(E,E,E)=0 .
$$
Then any connected midpoint-invariant field containing that value is constant in every dimension.

This value is orthogonally indecomposable. In dimensions at least three any common invariant subspace of its self-adjoint multiplication operators must be invariant under $L_e$, whose eigenspaces are $\mathbb Re$ and $E$. A nonzero invariant subspace contains $e$ or contains a nonzero $v\in E$. In the latter case $L_v v=\|v\|^2 e$ puts $e$ in the subspace. Then $L_u e=u$ for every $u\in E$, giving the whole space. The argument also applies in the plane.

## The finite calculations

For the plane this tensor is the mixed binary cubic $R$. Its symbol has a one-dimensional kernel with a generator satisfying $J_e(e,e,e)=-2$. The [planar certificate](PLANAR.md) includes its transverse eight-row minor.

In dimension three, the symbol has 45 rows and 30 columns. The indicated [29-row, 29-column minor](radial-ternary.json) has determinant $-2271041267171328000$. Its kernel contains a tensor with $J_e(e,e,e)=-6$. In an orthonormal basis with $e=e_0$, its independent entries are
$$
J_{0;000}=-6,\quad J_{0;0ij}=-12\delta_{ij},\quad
J_{i;00j}=-3\delta_{ij},\quad
J_{i;jkl}=8(\delta_{ij}\delta_{kl}+\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk})
$$
for positive indices. All unlisted entries vanish. The [integer verifier](verify_radial.py) constructs the full matrix, checks that this tensor lies in its kernel, and recomputes the nonzero minor. [Verification output](radial-verdict.json)

## Propagation to every dimension

Normalize the nonzero scalar multiple at the chosen point to one. Multiplying the *entire field* by a constant preserves the quartic identity and symbol rank. The proof below requires only that necessary condition.

Whenever a subspace $W\supseteq\mathbb Re$ is fixed, it is a subalgebra of $C$, meaning $K(W,W)\subseteq W$. Self-adjointness gives $K(W,W^\perp)\subseteq W^\perp$. Hence restriction in all four slots intertwines the ambient symbol with the symbol on $W$: for $h\in W$, the projection onto $W$ of $P_C(J)(h)$ equals $P_{C|W}(J|W)(h)$. This follows term by term in the defining quartic formula. It holds with arbitrary $J$.

Suppose $P_C(J)=0$ and $J_e(e,e,e)=0$. For every $W$ containing $e$ of dimension two or three, the preceding calculation forces $J|W=0$. Given arbitrary vectors $l,u$, the subspace spanned by $e,l,u$ has dimension at most three and may be extended to one of the tested dimensions. Thus $J_l(u,u,u)=0$ for every $l,u$. Polarizing the last three symmetric slots gives $J=0$. In particular the full symbol kernel has dimension at most one.

If the ambient symbol at this point is injective, the [open fiber argument](README.md) finishes the proof. Otherwise take its unique kernel generator $j$ normalized by $j_e(e,e,e)=-2$. The group of orthogonal transformations fixing $e$ preserves both the cubic and this normalization, so it fixes $j$. In particular $D=j_e$ is invariant under reflection about any plane containing $e$. Thus every such plane is a subalgebra of $D$ as well as $C$. In a plane $W$ the restricted $j|W$ and $D|W$ are exactly the normalized planar kernel vector and its first spatial half.

Let $n$ be the number of ambient derivative columns. If the field ever has symbol rank $n$ it is constant. Otherwise all $n$-minors vanish throughout the domain. At a matrix $M$ of rank $n-1$, the derivatives of these minors along $L$ vanish exactly when $L(\ker M)\subseteq\operatorname{im}M$. To see this, choose fixed row and column bases reducing $M$ to an identity block plus a zero final column and zero remaining rows. Differentiation of a minor consisting of the identity rows and one remaining row reads off the corresponding bottom entry in that final column.

If a candidate field derivative at the chosen value is $t j$, the differentiated minors in spatial direction $e$ imply $t\,P_D(j)\in\operatorname{im}P_C$, by the linear dependence of the quartic symbol on the cubic. If $t\ne0$ there is an ambient $H$ with $P_D(j)=P_C(H)$. Restrict to a plane $W$ containing $e$. Because both cubics preserve $W$, this gives
$$
P_{D|W}(j|W)=P_{C|W}(H|W).
$$
But the planar mixed minor from `PLANAR.md` has derivative $16320$ for precisely this perturbation. The rank-seven criterion in the preceding paragraph excludes the displayed inclusion. Thus the augmented equations at the ambient point have zero kernel, as required. Injectivity persists near this value; its fiber is open and closed. This proves constancy throughout the connected domain without a maximal-rank assumption.
