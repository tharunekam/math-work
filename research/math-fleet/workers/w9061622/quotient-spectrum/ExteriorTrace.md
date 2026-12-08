# Transferring core eigenvalues to the exterior graph

Use the two-exterior hypotheses and notation of TwoExteriorRankBound.md. Write the host adjacency in blocks C, B, Bᵀ, E, where E is the adjacency on the s exterior vertices. Put H=q²+q+1 and λ=4p−H. The previous principal Gram estimate gives λ>0 and sλ≥16p.

Every core and exterior vertex have exactly one common neighbor, since each chosen square is an entire component of the leave. The off-diagonal block of the host square therefore gives CB+BE=J. If u is a unit core eigenvector of C perpendicular to the all-ones vector and Bᵀu is nonzero, then E(Bᵀu)=−BᵀCu. On each of the three core spaces, C and BBᵀ commute. So an orthonormal common eigenbasis, restricted to nonzero Gram eigenvalues, maps to mutually orthogonal nonzero eigenvectors of E. The nonprincipal constant space and the alternating and zero spaces have residual ranks a,b,c. The sums of their squared C eigenvalues are respectively

  a q − H + p,     b(q+4) − 3p,     c(q+2) − 2p.

The sum of these three quantities is U = qa+(q+4)b+(q+2)c−H−4p. These same squared eigenvalues contribute U to tr(E²) on pairwise perpendicular exterior subspaces.

Let k=Bᵀ1, so that k_w counts core neighbors of w. The core row sum of C is q+1. Its Gram matrix has principal eigenvalue λ. Hence ‖k‖²=4pλ, ⟨1,k⟩=8p and Ek=4p1−(q+1)k. Each component of k and Ek is nonnegative, so ⟨k,Ek⟩≥0 gives (q+1)λ≤8p. The vector k is perpendicular to all three transferred residual subspaces. Extending the normalized transferred basis by k/‖k‖ and summing its squared images under E yields the degree-sum bound

  m = tr(E²) ≥ U + [4ps−16p(q+1)+(q+1)²λ]/λ.

Here m is the sum of exterior degrees. From the exterior two-walk count, m≥(q+1)(s−2q−2). Each core vertex uses one distinct pair of exterior neighbors; hence at most s(s−1)−8p ordered pairs have an exterior common neighbor. Cauchy applied to exterior degrees gives m(m−s)≤s[s(s−1)−8p]. If m≤s, the corresponding inequality with truncated natural subtraction holds as well.

For q=14 we have 53≤p≤60. For q=16 we have 69≤p≤77. Both bounds follow from λ>0 and (q+1)λ≤8p. The constant and alternating ranks satisfy the real-trace and nonsquare rational-conjugacy bounds in TwoExteriorRankBound.md. For q=16, the endpoint of the zero-space spectrum has square 18, which is nonsquare, so c is even. No parity assumption is needed for q=14. For each of the two q and the possible p, the verifier proves lower bounds on the three ranks and checks every s≤6q+9. The lower bound on m from transfer and exterior two-walks then contradicts the upper wedge bound. Every bounded decision is reduced by the Lean kernel with ordinary decide.

Together with the earlier q≤16 result and evenness, this proves q≤12 (host degree D=q+3≤15) for the two-exterior family. It gives order at most 397 immediately from 2p≤q(q+1)+2 and s≤6q+9. Keeping the principal condition (q+1)λ≤8p yields the stronger elementary bound p≤46 for q≤12 and q≥4: for q≥4 the inequality is 4(q−1)p≤(q+1)H, and the right-hand ratio is increasing for even q≥4. For q=2 the earlier quotient bound gives p≤4, and for q=0 the local cubic theorem applies. Thus the host has at most 265 vertices in this whole class. These are upper bounds; existence at the largest parameters remains open.

ExteriorTraceTransfer.lean proves the scalar exclusions using only Init. The graph-to-matrix deductions in this note are a mathematical derivation. This does not settle the registered Ramsey conjecture.
