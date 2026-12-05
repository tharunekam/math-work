# Four residual normal forms for a nine-element pointwise host stabilizer

Conditional reduction for the regular translation geometry at (2187,3,27). This does not establish or refute the registered existential theorem, and changes no constructive search reservation. Use the fixed-plane bound at 2d8c8111546d15932c6cffbca63e734b362c9f4d and the rank-two kernel analysis in README.md in this directory. The case dim W=3 was excluded there. Here assume dim W=2.

## Normal form

Let K be the elementary abelian order-nine kernel fixing the three-dimensional host H pointwise. Split V=H+W+T, with W,T two-dimensional and T a complement to W in V/H. As in the previous proof, each nonzero B_g:T→W is invertible, g→B_g is additive, and A_g B_h=A_h B_g. Identify T with W by B_1 for any chosen generator 1. For an independent generator a, write B_a as the endomorphism L. Since all nonzero F_3-linear combinations of I,L are invertible, L has irreducible characteristic polynomial of degree two. Identify W,T and K with F_9 so that B_w(t)=wt; the field generator can be chosen to satisfy a²=-1 by a change of basis of K. The relation A_w B_1=A_1 B_w on T implies A_w(u)=J(wu) for the injective map J=A_1|W: F_9→H. Identify H with F_9+F_3 using J and any complementary vector. Thus

    g_w(h,r,u,t)=(h+wu+A(w,t), r+C(w,t), u+wt,t),

where h,u,t∈F_9, r∈F_3. The group law implies that A(w,t)−w²t/2 is F_3-bilinear in (w,t), and C is bilinear, because the cross term in A(w+w',t) is ww't. This argument uses linearity of each original matrix in its vector input, and additivity after subtracting the quadratic term.

Every F_3-bilinear map E:F_9×F_9→H decomposes uniquely as

    E(w,t)=F(wt)+G(wt³)

for F,G:F_9→H linear over F_3. Indeed both spaces of maps have dimension 12; if this expression vanishes, t=1 gives F=−G, and choosing t∉F_3 shows G((t³−t)w)=0 for every w, whence G=F=0. Apply this to the residual (A−w²t/2,C). Subtract F(u) from the H coordinate to remove the first summand.

Write G(z)=(α z+β z³, Tr(γ z)), for α,β,γ∈F_9, using nondegeneracy of the field trace pairing. The expression α w t³ in the first coordinate can be removed by the linear coordinate change u'=u+α t³. The resulting form is

    g_w(h,r,u,t)=(h+wu+w²t/2+β w³t, r+Tr(γ w t³), u+wt,t).

Here (wt³)³=w³t because t⁹=t. No restriction has been imposed on β,γ at this stage.

For p,q∈F_9* the change w'=pw, t'=qt, u'=pq u, h'=p²q h, r'=r takes the parameters to β'=β/p and γ'=γ/(p q³). Choose p=β if β≠0 (otherwise p=1), and when γ≠0 choose q³=γ/p (the cube map on F_9 is bijective). Therefore all possible actions are conjugate, with the group parametrization allowed to change, to one of four choices (β,γ)∈{0,1}². We claim only this exhaustive reduction, not that the four possibilities are pairwise inequivalent.

## Cap reduction

Let S be the invariant 112-direction short cap. Four shorts lie in H (u=t=0). If t=0 and u≠0, any w≠0 produces a projective orbit of three collinear points under g_w, since the increment in h is wu≠0 and all other coordinates are unchanged. Such a point cannot be short. All 108 remaining shorts thus have t≠0. Normalize t to one of the four representatives 1,a,1+a,1−a, where a²=−1. Within each chart the action is free and has 27 orbits of size nine. A unique orbit representative has u=0, and is specified by (c,d)∈F_9×F_3. Its nine points are explicitly

    (c+u²/(2t)+β u³/t², d+Tr(γ u t²), u,t),  u∈F_9.

Consequently the entire rank-two-kernel obstruction is reduced to four finite 108-vertex orbit problems (select 12 orbits and a quadrangle of four fixed points). One can enumerate all forbidden orbit pairs and triples by projective lines, optionally discarding the infinity restrictions for a safe relaxation. The normal form is independent of any Bose embedding.

## Additional structural restriction

Every host invariant under a nonidentity member g_w and unequal to H restricts to a single size-three unipotent Jordan block: its restriction cannot be trivial because Fix(g_w)=H. Its projection to T is at most one-dimensional since N=g_w−I induces zero on T, and the cyclic Jordan basis consists of x,Nx,N²x. Moreover N²x=(w²t,0,0,0), so its unique fixed projective direction lies in J(F_9), the two-dimensional subspace of H, and is short by the local cyclic-permutation classification. In particular every host whose projection onto T is surjective has trivial K stabilizer and occurs in a nine-host orbit.

The reduction is purely mathematical and not yet Lean-checked. No claim of a cap obstruction for all four remaining normal forms is made here.
