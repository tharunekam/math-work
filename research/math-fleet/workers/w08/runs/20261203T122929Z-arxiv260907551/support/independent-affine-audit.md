# Independent mathematical audit of affine rigidity

Reviewed affine/affine-fourth-order-rigidity.md, SHA-256 5bce3f566a8c31b544684aa48ccb15170cac62aac07cf5ccf44b85c2caca7aa2.

**Verdict.** I find the proof valid for affine fields in arbitrary finite-dimensional real Euclidean spaces. It also gives the stated zero-point derivative corollary for smooth fields. This is a mathematical review of that manuscript. The unrestricted smooth conjecture remains open in this work.

## Reduction to an algebraic identity

I compared the starting equation to Nielsen and Okamura, arXiv:2609.07551v2, §9, equation (9.2) and Theorem 9.2. The source coefficients are respectively 2, 5, and −4. Inserting the affine field gives an affine function of the base point for every fixed direction. Vanishing on a nonempty open set forces its linear part to vanish on the whole vector space, even if the base domain does not contain the origin. Symmetry in the three fiber slots passes to the differentiated tensor. [Primary source](https://arxiv.org/html/2609.07551v2#S9)

Using the manuscript's \(L,M,p,b,q\), differentiation in the direction \(b\) of \(L(h)x=D_x(h,h)\) gives \(2D_x(h,b)\). The other two terms give \(5L^2x-4MLx\). The scalar contraction of these three terms with \(h\) gives \(\langle Lx,5p-2b\rangle=0\). In particular \(q\) is orthogonal to \(b=Lh\). This independently yields \(5\langle p,b\rangle=2|b|^2\), \(\langle p,q\rangle=|q|^2/5\), and the norm bound on \(b\). The identities \(dp=3L^T\) and \(db=L+2M\) use only the three fiber-slot symmetries.

## A real zero is a common radical

At a zero of \(p\), the norm bound gives \(b=q=0\). Differentiating \(L^Tq=0\) and subtracting the transpose of \(5L^2=4ML\) gives \(5(L^T)^2=L^TL\). Transposing once more gives \(5L^2=L^TL\). Hence \(L\) preserves every eigenspace of \(L^TL\). At a positive eigenvalue \(\mu\), \(L/\sqrt{\mu}\) would preserve norms on this eigenspace and its square would multiply by \(1/5\), which is impossible. Thus \(L=0\). The bound on \(b\) gives \(db=0\) at the zero because \(p\) is differentiable with \(dp=0\). Hence \(M=0\). Polarization of the mixed cubic coefficients proves that the real zero set \(Z\) is linear.

I checked the stronger common-radical claim with respect to a fixed unit \(z\in Z\). Use \(H=z^\perp\) and \(h=tz+y\). For each \(a,w\in H\), the coordinate formulas are

* \(\langle z,La\rangle=T(a;z,y,y)=\langle P,a\rangle\) and \(Lz=D_z(y,y)=v\).
* \(\langle w,La\rangle=2tT(a;z,w,y)+T(a;w,y,y)\).
* \(\langle z,Ma\rangle=T(y;z,a,y)=\langle B,a\rangle\). Both \(zz\) entries vanish identically in \(h\).

Thus the \(H\) rows of \(L^Th\) and \(Lh\) have linear coefficients \(3P\) and \(v+2B\). The \(zz\) entries of \(ML,L^2\) are \(\langle B,v\rangle,\langle P,v\rangle\), respectively. Combining the \(zz\) equation with the coefficient of \(t\) in \(\langle v,q_H\rangle=0\) gives \(\langle B,v\rangle=|v|^2/4\) and \(\langle P,v\rangle=|v|^2/5\). A nonzero maximum of \(|T(z;y,y,y)|\) on the unit sphere has \(v\) nonzero and parallel to \(y\), where \(\langle B,y\rangle=\langle P,y\rangle\). The contradiction proves \(D_z=0\). This includes \(\dim H=1\). The manuscript handles \(H=0\) separately.

With \(v=0\), the three linear coefficients of \(t\) in the transposed \(zH\) rows of \(dL[b],\,4ML,\,5L^2\) are \(4N^TB,\,8N^TB,\,10N^TP\), respectively. The coefficient of \(t^2\) in the \(H\) row of \(L^Tq\) is \(2N^T(15P-4B)\). These give \(N^TB=0\), hence \(0=\langle y,N^TB\rangle=|B|^2\). Differentiating \(0=\langle P,y\rangle\) gives \(P+2B=0\). Polarization then kills the remaining one-\(z\) tensor component. No symmetry exchange between the distinguished base slot and a fiber slot is required.

## Fibers and the smooth corollary

Because every member of \(Z\) annihilates each of the four slots, the tensor and all operations in the algebraic identity restrict to \(W=Z^\perp\). On \(W\) the only zero of the restricted \(p\) is zero. If \(W\neq0\), the unit sphere gives \(|p(h)|\ge c|h|^3\) for a positive \(c\), so each nonempty fiber is compact. No regular-value or manifold condition enters. A local two-sided solution of \(\dot h=q(h)\) through a maximum or minimum of \(\langle u,h\rangle\) on the fiber \(p=u\) remains in that fiber since \(dp\,q=0\). The derivative at the extremum equals \(|q|^2/5\) and vanishes. It follows that both extremal values are zero from \(\langle h,q\rangle=3\langle p,h\rangle\). Thus \(\langle p,h\rangle=0\) everywhere on \(W\) and its gradient \(p+3b\) vanishes identically there. The relation \(5\langle p,b\rangle=2|b|^2\) now forces \(p=b=0\). Polarization and the common-radical conclusion prove \(T=0\) on the full space.

At a zero of a smooth field \(K\), differentiation of the source equation in any base direction kills each term involving the second derivative because it contains \(K\) at that point. The resulting equation for \(DK\) is exactly the algebraic affine identity. For general smooth fields at nonzero values, the second-derivative terms survive.
