# Transportation dual for sharp degree-constrained fractional square bounds

Use the two normalized finite probability spaces, signed edge kernel S∈[−1,1], signed row and column means u_i,v_j and Hilbert-space kernel inner product ⟨S,Y⟩=E_ij S_ijY_ij. The fourth Schatten power is N(S)=tr[(SS*)²] with products composed using the normalized weights. The signed four-cycle identity converts any lower bound on N(S) to a lower bound on the directed-square count with these prescribed degrees.

For any real trial kernel T, let Y=TT*T, meaning Y_ij=E_{k,l}T_il T_kl T_kj. For any real row and column potentials a_i,b_j, every feasible S satisfies

    N(S) ≥ 4 E_i[a_i u_i]+4 E_j[b_j v_j]−4 E_ij |Y_ij−a_i−b_j|−3N(T).

This formula gives the exact minimum of N(S) on the degree polytope when its right side is maximized over all trials and potentials. Its individual lower bounds remain directly checkable without finding an optimizer.

The Schatten Hölder inequality, followed by scalar Young, gives 4⟨S,TT*T⟩≤N(S)+3N(T). Equivalently this is the supporting tangent of the convex differentiable function N at T. Since the margins of S are fixed, ⟨S,a+b⟩=E_i a_i u_i+E_j b_j v_j. Bounding each remaining cell product below by −|Y_ij−a_i−b_j| gives the certificate.

For sharpness take a minimizing S_* in the nonempty degree polytope, which exists by compactness. At this minimizer the directional optimality condition on every line segment to another feasible S shows that S_* also minimizes ⟨S,Y⟩ with Y=S_* S_*^* S_*. The latter is a finite transportation linear program with box constraints. Its dual max_{a,b} [E a u+E b v−E |Y−a−b|] follows by minimizing the separate cell variables over [−1,1]. Finite linear-program duality gives an attaining pair of potentials. Taking T=S_* realizes equality in the tangent and hence in the certificate. The same argument works when some margins force cells to the box boundary.

For a uniform 2×2 rectangle with signed entries [[−1,1],[1,1]], take T=S, a=(0,1), b=(−1/2,1/2). Then Y=S/2 and the two-step bound is exact. Without the entry bound the rank-two optimum from DEGREE_KERNEL_OPTIMUM.md has lower fourth power: its standardized interaction coefficient is the root of k³+k/2+1/8=0, which lies strictly between −1/2 and zero, whereas capacity forces k=−1/2. This example distinguishes the sharp bounded and unbounded real relaxations.

Run `node verify_degree_transport.mjs`. It directly computes the signed fourfold trace, tangent and priced lower bound for 9,504 weighted orientations/trials, and separately checks equality for the displayed capacity example. The dual proves a sharp relaxation for fractional edge scores with prescribed degrees. It does not transfer a selected missing-face cover or itself prove the stationary inequality.
