# A signed Hankel determinant in the six-component case

This is a necessary condition in one previously unresolved thirteen-endpoint forest, not an exclusion of that forest. The six-component split is (2,2,2,2,2,3). Its unique hull pattern has J=K=(0,1,2,3,4,5) and just one true side subangle. The [rank stream](six_component_rank_stream.txt) gives two words. Consider only the word 0000000000020, in which the true short side's positive distance has rank two. Write L₁<⋯<L₈ for the **squared** positive distance values in increasing order.

Use cyclic labels p₀,…,p₁₂. Define x_i=p_(11−i) and y_j=p_(12+j mod 13). For i,j≥0 and i+j≤6, the rank table forces

    |x_i−y_j|² = L_(2+i+j).

This includes the cases i+j=6: those chords are diameters and have rank eight. It can be verified from the recorded row at every one of the 28 indicated pairs. Thus the 4-by-4 cross table on i,j=0,…,3 is Hankel (constant on its antidiagonals).

Set s_k=L_(k+2)−2L_(k+1)+L_k for k=2,…,6. The 3-by-3 symmetric Hankel matrix H_ij=s_(2+i+j), 0≤i,j≤2, has **rank exactly two**, and

    s₂s₄ < s₃²,   s₃s₅ < s₄²,   s₄s₆ < s₅².
    s₂(s₄s₆−s₅²)−s₃(s₃s₆−s₄s₅)+s₄(s₃s₅−s₄²)=0.

Indeed, write u_i=x_(i+1)−x_i and v_j=y_(j+1)−y_j. Taking mixed differences of the cross table gives H_ij=−2u_i·v_j. Such a matrix has rank at most two. The minor on rows i,i+1 and columns j,j+1 is 4 det(u_i,u_(i+1))det(v_j,v_(j+1)). The x-chain walks backwards around the strictly convex hull of the diameter endpoints and the y-chain walks forwards. The two area determinants have strictly opposite signs. Thus every adjacent minor is negative and the matrix has rank exactly two. These identities are independently given in the algebraic source PlanarDistanceMinors.lean. For example, seven squared lengths L₂,…,L₈ in quadratic progression, or with their second differences in geometric progression, are impossible for this word. No sign assumption on an individual second difference is needed.

There is also an affine pairing between the two five-site chains x₀,…,x₄ and y₀,…,y₄. In fixed orthonormal coordinates set X_i=x_i−x₀, Y_i=y_i−y₀. Whenever i+j≤6, symmetry of the squared cross table and subtraction of its zeroth row and column give X_i·Y_j=X_j·Y_i. Define the linear map T by T X₁=Y₁, T X₂=Y₂; these are bases by general position. The equality for i=1,j=2 makes T self-adjoint for the Euclidean inner product. For i=3,4 the equalities with j=1,2 imply Y_i=T X_i, since X₁,X₂ span. The map is invertible and reverses orientation (opposite hull walks). In particular it has two real eigenvalues of opposite signs. This is stronger than an assumed arbitrary relative placement but does not yet force a Euclidean isometry.

If t=y₀−x₀, equality of |x_i−y₀|² and |x₀−y_i|² gives the explicit equation X_iᵀ(I−T²)X_i−2(t+Tt)·X_i=0 for i=0,…,4. A prospective next step is to impose the unused known distances outside this triangular block and the rank inequalities to restrict T. The rank-one word has a different table and is not covered. In six components only one true side angle exists: the two-component x<1/5 estimate from nine true subangles must not be copied here.
