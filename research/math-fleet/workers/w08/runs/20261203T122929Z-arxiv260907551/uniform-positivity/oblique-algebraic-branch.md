# Exclusion of the remaining oblique shape on algebraic branches

Use the notation and results of `radical-leaf-transport.md`. This is a conditional result. Suppose the coordinate functions of the analytic continuation of the leaf cubic $C_t$ are real algebraic over $\mathbb R(t)$. Then every shape is zero. It is enough that the continuation begins at a point where the differential of the polynomial map $C\mapsto |C(y,y)|^2$ is injective on symmetric cubics. Indeed, select a square invertible minor of this differential. The corresponding components of the norm polynomial have an algebraic local inverse (restrict the polynomial graph to a small neighborhood where the inverse-function theorem gives uniqueness; that inverse is semialgebraic and analytic). The norm transport prescribes these components rationally in $t$. The resulting analytic semialgebraic germ is algebraic, and its polynomial relations continue over the parameter interval by analyticity. More generally, the computations below only need convergent Puiseux expansions at one infinite end of the real parameter axis.

It suffices to treat a semisimple zero eigenvalue with complementary invertible sector having no real eigenvalues. Put $E=\operatorname{im}M_0$, $F=E^\perp$, $N=\ker M_0$. Let $P$ be the projection onto $E$ along $N$ and write $J=P|_F$. In particular $P(f+v)=Jf+v$. As $t\to+\infty$, $-tM_t=P+O(1/t)$, $G_t|_E=O(t^{-2})$, and $G_t\to I-P$. With respect to the *orthogonal* splitting $F\oplus E$, norm transport and polarization show

$$C_{FFF}=O(1),\quad C_{FFE}=O(t^{-2}),\quad C_{FEE}=O(t^{-4}),\quad C_{EEE}=O(t^{-4}).$$

For instance $Q_t(x,y)=C_t((I-tM_0)^2x,(I-tM_0)^2y)$ is bounded because its squared diagonal norm is fixed, and $C_t(f,v)=Q_t(G_tf,G_tv)=O(t^{-2})$, $C_t(v,v')=O(t^{-4})$ for $v,v'\in E$. Cubic symmetry moves the $E$ slots into the input slots to yield the asserted estimates.

Real algebraicity and the finite Puiseux theorem now give limits of all four bounded rescaled components, denoted $c$, $B$, $D$, $H$ in order. Write $k=c(f,f)$, $L_f=c(f,\cdot)$, $B_v:F\to F$ for the symmetric one-$E$ slice, $D_f:E\to E$ for the symmetric two-$E$ slice, and $H(v,v')\in E$ for the three-$E$ product. Since the expansions are in fractional powers of $1/t$, the corresponding derivatives $A=C'_t$ have leading terms $o(t^{-1})$, $-2t^{-3}B+o(t^{-3})$, $-4t^{-5}D+o(t^{-5})$, $-4t^{-5}H+o(t^{-5})$. For each component the same derivative estimate with the little-o remainder holds if its leading coefficient vanishes. The tensor limit of $C_t$ is $c$ extended by zero on $E$.

The cubic $c$ has full support on $F$. Its squared gradient norm at $y$ is $P_0((I-P)y)$. A constant direction of that polynomial on $F$ would produce $0\ne n\in N$ with $C_0(n,N)=0$. For this $n$, $C_0(n,n)=0$ and the null-direction trace invariant proved in `radical-leaf-transport.md` gives constancy of $\|C_0(n,G_t\cdot)\|_{HS}^2$. This tends to zero since $G_t\to I-P$ has image $N$, contradicting full support of $C_0$.

Consider the previously derived identity

$$2L_y A(y,y)-4A(y,C_t(y,y))+4L_y^2 M_ty+10L_y M_t C_t(y,y)-4C_t(C_t(y,y),M_ty)=0,$$

where $L_y$ here denotes multiplication by $y$ for $C_t$. At $y=f\in F$, multiply its $E$ component by $t^3$. Only the second term survives in the limit, giving $\langle B_v f,k\rangle=0$ for all $v\in E$. Next take the coefficient linear in $s$ at $y=f+sv$, project onto $F$ and multiply by $t^3$. The five terms in order give

$$-8L_f B_v f,\quad 8B_v k,\quad -4L_f B_v f,\quad 0,\quad 4B_v k.$$

Thus $L_f B_v f=B_v k$. In an eigenbasis of the self-adjoint $B_v$, polarization yields $(b_i+b_j-2b_l)c_{ijl}=0$, where $b_i$ is the eigenvalue at $i$. By permuting the three slots of $c$, every nonzero coefficient joins only equal eigenvalues. On each eigenspace of eigenvalue $b$, the first equation gives $b\,c(f,f,f)=0$ there. Polarization and full support of $c$ then force $B_v=0$.

Now take the same linear-in-$s$ coefficient, project onto $E$, and multiply by $t^5$. The five terms give

$$0,\quad 16D_k v,\quad 0,\quad-10H(v,Jk),\quad 4D_k v.$$

For example the fourth term at this order uses $C_t(v,M_t C_t(f,f))_E$, whose limit after scaling is $-H(v,Jk)$. The companion term $C_t(f,M_t C_t(f,v))_E$ is smaller. Terms in the first, second and third expressions containing the product of two one-$E$ blocks, including one differentiated block, are of strictly smaller order by $B=0$ and Puiseux differentiation. The vectors $k=c(f,f)$ span $F$. Hence

$$D_zv=\tfrac12 H(v,Jz)\qquad(z\in F,\ v\in E).$$

For $v\in E$, put $d(v)=\lim t^4 C_t(v,v)$, $h=H(v,v)$. This gives $d(v)=(J^T h/2,h)$ in the orthogonal $F,E$ decomposition. At $v$ multiply the shape identity by $t^8$, with shape rescaled by $-t$. Since $-tM_t v\to v$ within $E$ and the restricted quartics $t^8P_t|_E$ converge, the limiting identity is

$$4|d(v)|^2=5\langle d(v),P d(v)\rangle.$$

The right side minus the left is $|h|^2+(3/2)|J^T h|^2$. Therefore $h=0$ throughout $E$, hence $D=H=0$. For $n\in N$ and $v\in E$, norm transport also says

$$P_0(n+v)=|C_t(n+(I-tM_0)^2v,n+(I-tM_0)^2v)|^2.$$

Here the mixed term tends to zero since $(I-tM_0)^2v=O(t^2)$ and $B=0$. Its two-$E$ term tends to zero since $D=H=0$. Hence $P_0(n+v)=P_0(n)$, contradicting full support of $C_0$.

The ODE continuation of a general smooth solution is known to be analytic at each *finite* real parameter, but bounded real analyticity on the whole line does not imply Puiseux regularity at infinity. The argument therefore leaves open the oblique case where an algebraic branch cannot be justified. It does not prove rigidity for an exceptional cubic of full spatial support.
