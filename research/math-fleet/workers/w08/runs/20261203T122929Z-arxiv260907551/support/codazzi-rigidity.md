# Rigidity for smooth Codazzi cubic fields in all dimensions

**Theorem.** Let \(C\) be a smooth symmetric cubic tensor on a connected Euclidean open set and denote its associated product by \(K\). If \(D C\) is symmetric in all four slots and \(K\) satisfies the fourth-order identity (9.2), then \(C\) is constant. This covers, for example, \(C=D^3\phi\) for a smooth scalar function \(\phi\). The symmetry of \(DC\) is the Euclidean Codazzi condition on \(C\). Local midpoint complementarity implies the required fourth-order identity by Theorem 9.2. [Nielsen and Okamura, §9](https://arxiv.org/html/2609.07551v2#S9)

At each point and every direction \(h\), introduce the self-adjoint operators \(L_zv=K(z,v)\) and \(A v=(D_h K)(h,v)\). Put \(L=L_h,\; v=Lh,\;w=Ah\). Symmetry of \(DC\) gives \((D_v K)(h,h)=Av\), so (9.2) reads

\[
2Lw+Av=0.
\]

Pairing with \(h\) gives \(3\langle w,v\rangle=0\). Differentiating that scalar polynomial in \(h\), the derivatives of \(v,w\) are \(2L,3A\) respectively. Thus \(2Lw+3Av=0\). Subtracting gives \(Av=Lw=0\). Differentiating the identity \(Lw=0\) once more in \(h\) gives \(L_w+3LA=0\). In particular \(LA\) is self-adjoint, so \(L,A\) commute.

Fix \(h\) and restrict the base point to an open line segment \(x+th\) in the domain. Write \(M(t)=L_h(x+th)\). Then \(M'=A\), \([M,M']=0\), and \(MM'h=0\). At any point of locally constant rank of \(M\), take a differentiable local section \(z\) of its kernel. Differentiating \(Mz=0\) gives \(M'z\in\operatorname{im}M\). Commutation gives \(M'z\in\ker M\) as well. Thus \(M'\) annihilates \(\ker M\), since this kernel is orthogonal to the image and the kernel has a differentiable local frame. Now \(M'h\in\ker M\), but \(M'h\) is perpendicular to that kernel by self-adjointness of \(M'\). Therefore \(M'h=0\).

Points of locally constant rank are dense along the line segment. On any smaller open interval a point of maximal attained rank has a neighborhood of that same rank, by a nonzero minor if the maximum is positive. By continuity \(M'h=0\) at every base point on the segment. This proves \((D_hK)(h,h)=0\) at every point and in every direction. Polarization in the three copies of \(h\) and symmetry of \(DC\) imply \(DC=0\). Connectedness gives the conclusion.
