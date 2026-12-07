# Removing radial and part-scaling directions from the stationary Hessian

Work at the positive limiting model for a support-minimal stationary violation of the normalized coefficient-eight square-cover inequality. The argument allows any missing coefficient K≥0 whenever its stationary equations and positive semidefinite Hessian hold. Use the marks from the fixed smooth generic sequence. Their incoming Gram matrix is G, with s_i=G_ii. Every strictly active row is marked, and each marked row has outgoing mass U_u=1−r_u in the limit. Let h_A,h_B be the respective marked masses, Z_i the first residual moments and Z=Z_A+Z_B. All sums below use actual limiting vertex weights.

Write Q for the limiting Hessian divided by six from SECOND_ORDER.md. Its same-part entries are G_ij+(K/6)F_ij, where F_ij is the selected middle mass and F_ii=0. Across parts its entries are −r_source+(K/6)M_ij. For i in A put C_i=Σ_{j in A}p_j F_ij and I_i=Σ_{u→i}p_u r_u. Let a,b be the vectors of vertex weights supported on A and B separately. Direct multiplication gives

    (Qa)_i=s_i−I_i+(K/6)C_i,      (Qb)_i=I_i−r_i−(K/6)C_i,
    (Q(a+b))_i=s_i−r_i.

Indeed the marked opposite incoming Gram contribution in Qa equals Σ_{u→i, marked}p_u U_u=s_i−I_i. Across parts the residual contribution is −r_i U_i−I_i. Every missing face at i has two other vertices, while endpoint faces count exactly once in C_i. The cross-part selected contribution is thus (K/6)(2M_i−C_i). The stationary marginal (K/6)M_i=I_i−r_i²/2 and r_i U_i=r_i−r_i² give Qb. Interchange parts for i in B. Summation gives the two-scaling Gram entries

    a'Qa=h_B−2Z/3,    a'Qb=−Z/3,    b'Qb=h_A−2Z/3.

For example, Σ_{i in A}p_i s_i=h_B−Z_B and Σ_{i in A}p_i I_i=Z_B−D_B. Also Σ_{i in A}p_i C_i=2M_AAB, where K M_AAB=4Z_B−2Z_A−3D_B. These give the first equality, and summing the radial identity gives the mixed term.

For any two distinct i,j in A let d=e_i−e_j, E_ij=G_ii+G_jj−2G_ij and let Δ mean the value at i minus the value at j. Set u=Δs−ΔI+(K/6)ΔC and v=ΔI−Δr−(K/6)ΔC. Positive semidefiniteness applied to d−x a−y b gives, simultaneously for all real x,y,

    K F_ij ≤ 3 E_ij − 3[2xu+2yv−(h_B−2Z/3)x²+(2Z/3)xy−(h_A−2Z/3)y²].

This form requires no inverse and includes singular scaling blocks. With x=y the unknown selected incidences and incoming residuals cancel. Write H=h_A+h_B−2Z≥0 and y_i=s_i−r_i. When H>0 this yields

    K F_ij ≤ 3 E_ij − 3(y_i−y_j)²/H.
    (s_i−r_i)² ≤ H s_i.

The second bound uses the single coordinate e_i in place of d. When H=0, all y_i vanish by Gram Cauchy, so no division is needed. For the two-scaling formula, if both diagonal entries form a nonsingular Gram block V, the correction is exactly 3 (u,v) V⁻¹ (u,v)'. The same statements hold with the parts exchanged. The coordinate correction shares a Gram direction with the square-root norm bound of SIGNATURE_SLACK_METRIC.md. To combine them without double counting, project first.

Indeed Q−(Qp)(Qp)'/H is positive semidefinite for H>0 and p=a+b. The projected same-part Gram diagonal is σ_i=s_i−y_i²/H and its i,j entry is G_ij+(K/6)F_ij−y_i y_j/H. Therefore

    K F_ij ≤ 6[√(σ_i σ_j)−G_ij+y_i y_j/H].

This yields both the radial pair cut and its projected norm strengthening. More generally after projecting off any span of directions, Cauchy applies to the remaining Gram, including after both side directions when V is invertible.

Summing the radial pair inequality over unordered A pairs gives the all-support cost bound

    K M_AAB H + 3[A Σ_A p_i y_i²−(h_B−Z)²]
       ≤ 3H Σ_{u in B marked}p_u U_u(A−U_u).

Here Σ_A p_i y_i=h_B−Z. Each marked opposite vertex distinguishes a pair of total unordered product mass U_u(A−U_u). This cleared formula is valid also at H=0. No support-size estimate, atom-size estimate or computed enumeration enters this deduction. These are necessary conditions for the chosen stationary model. They give a further restriction on the selected pair budget and do not by themselves prove the target inequality.

Run `node verify_radial_hessian_projection.mjs`. The algebra diagnostic uses integer weights, an arbitrary integral threshold and arbitrary mixed covers to test the unconditional identities modulo the explicitly displayed stationarity defects. A separate exact Gram diagnostic checks the projected norm, coordinate, and two-part variational inequalities on integer Gram matrices, including singular cases.
