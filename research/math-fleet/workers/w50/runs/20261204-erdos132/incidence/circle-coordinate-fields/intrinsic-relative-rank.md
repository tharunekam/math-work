# Intrinsic relative rank of the squared-distance palettes

For any finite base B of h≥2 distinct sites inside the finite planar set A, let F_B and F_A denote the real fields generated over Q by the respective squared distances. Put d = trdeg(F_A/F_B). Let M be the maximum number of unordered pairs of distinct base sites exchanged by one line reflection. The exact-relative-minimum.md inequalities admit this intrinsic parameter:

* d=2r implies D(A) ≥ D(B)+rh+r(r−1)/2.
* d=2r+1 implies D(A) ≥ D(B)+(r+1)h+r(r+1)/2−M.

Here D is the count of positive distances. The same formulas give the minimum for each fixed base when one may freely choose the number of additional sites.

Choose distinct b₀,b₁∈B. Use complex coordinates and send x to z=(x−b₀)/(b₁−b₀), so b₀,b₁ go to 0,1. All resulting squared distances are divided by the nonzero base squared length c=|b₁−b₀|²∈F_B. Thus c belongs to the comparison field throughout. Write u=|z|² and v=|z−1|². The two normalized coordinates z and its conjugate are the roots of

    T²−(1+u−v)T+u.

For a base site u,v∈F_B, and for a site of A they belong to F_A. Zero values at the anchors are already in both fields. Hence all normalized base coordinates and their conjugates lie in the algebraic closure K of F_B in C. All normalized A-coordinates are algebraic over F_A. Conversely every original squared distance is c times (z−w)(conj z−conj w), and so belongs to the coordinate field with c. Algebraic scalar extension does not change transcendence degree. In particular trdeg_K K(z,conj z : z normalized from A)=trdeg(F_A/F_B), to which the earlier fixed-base theorem applies. The same independently generic realizers work over this comparison field. The base-reflection capacity is unchanged by the initial similarity.

Coordinate-rank source uses Mathlib's algebraic matroid on C over the starting field. Source-level and native statements are recorded individually in the hosted run manifests. No assertion about the unrestricted Erdos 132 first part follows solely from bounded rank.
