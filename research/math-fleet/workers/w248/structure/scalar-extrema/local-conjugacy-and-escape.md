# An exact integral local model and escape estimates around the registered central peaks

Let Γ=PSL₂(Z) with the symmetric standard generators s,t,t⁻¹. Let |·| denote its word length, let Qₙ=SL₂(Z/n)/{±I}, and use the corresponding word metric downstairs. Write C=[[3,1],[1,0]], B=C²=[[10,3],[3,1]], β=(11+3√13)/2 and α=β^(1/8). For j≥2 let U₀=0, U₁=1, U_{j+1}=11U_j−U_{j−1}, n=3U_j, u=U_j−U_{j−1}, D=8j and z=[uI]∈Qₙ. The exact-distance result in this directory gives |z|=D and Bʲ=uI+nC. Every neighbor of z has distance D−1.

For every nonnegative integer r satisfying

    n > 8 α^(2r+2) + 5,

the following identity holds simultaneously for all g∈Γ with |g|≤r:

    d_Q(1,z·g mod n) = dist_Γ(g, {P B^(−j) P⁻¹ : P∈Γ}).

The radius r can grow as D/2 minus an absolute constant. The n on the left is the actual modulus of the registered problem. The right side is an ordinary distance in a single infinite, fixed group.

There is an absolute constant K with the following consequence. Among the integral elements g of length exactly r, the number satisfying |z·g mod n|≤D+a, for any integer 0≤a≤r, is at most K(r+a+1)φ^((r+a)/2), where φ=(1+√5)/2. Their reductions are distinct. The whole sphere has size comparable to φʳ. Thus, although every first step from z goes inward, the fraction of radius-r directions that gain at most a in distance is O((r+a+1)φ^(-(r−a)/2)). In particular, for any fixed θ<1 it tends exponentially to zero when a≤θr and r tends to infinity within the displayed range. This describes local contributions to nearby spheres. It does not determine the total sign of successive registered layer sizes.

## The short integral lifts

Use the verified-in-the-research-argument open-word norm inequality ∥M∥₂≤α^(ℓ+1) for any word of length ℓ. It is the standard translation-run block bound proved in the predecessor work and used in exact-central-distances.md. For such a g, lift a shortest word from 1 to z·g in Qₙ to L∈SL₂(Z). Its length is at most D+r by concatenation. Choose the sign of L so M=Lg⁻¹ reduces exactly to uI modulo n. Signs leave the operator norm and the projective integral word unchanged. Write M=uI+nX with X integral. We have ∥M∥₂≤α^(D+2r+2). Since n=(αᴰ−α^(−D))/√13, one has αᴰ/n<4 for j≥1, and 0<u/n<1. Each entry of X is bounded in absolute value by 4α^(2r+2)+1.

Taking determinants of uI+nC and uI+nX gives

    n(det X+1)+u(tr X−3)=0.

The scalar is a unit modulo n because det(Bʲ)=1. Hence n divides tr X−3, whose absolute value is strictly below n by the displayed radius assumption. We obtain tr X=3 and det X=−1. Cayley–Hamilton now gives X²=3X+I. The same polynomial reduction expressing C^(2j)=uI+nC applies to X, or follows by induction in Z[x]/(x²−3x−1). Thus M=X^(2j).

Every integral two-by-two X with this trace and determinant is SL₂(Z)-conjugate to C. Here is an elementary proof of the integral step. Its irreducible characteristic polynomial defines the field K=Q(√13), with λ=(3+√13)/2 acting as X on Q². Choose an identification of this one-dimensional K-vector space with K. The image of Z² is a lattice stable under Z[λ]=Z[ω], ω=(1+√13)/2. After clearing denominators it is an ideal. The ring Z[ω] is norm-Euclidean: for x+yω∈K, choose an integer b nearest y and an integer a nearest x+(y−b)/2. The norm of the difference from a+bω is

    ((x−a)+(y−b)/2)² − 13(y−b)²/4,

which lies between −13/16 and 1/4. So its absolute value is less than one. The ideal is principal. In a basis obtained by multiplying the fixed basis of Z[ω] by one generator of the fractional ideal, multiplication by λ has the same matrix for all such X. This gives conjugacy with C in GL₂(Z). If the conjugator has determinant −1, multiply it on the right by C, which centralizes C and has determinant −1. This gives the desired SL₂(Z) conjugator.

Consequently M=P Bʲ P⁻¹. Conversely every such conjugate reduces to uI, giving a candidate representative of z·g after multiplication by g. Taking the minimum and using |Mg|=d_Γ(g,M⁻¹) proves the exact local identity. If matrices of length at most r coincide projectively modulo n, their signed difference has entries bounded by 2α^(r+1)<n and so is zero over Z. This proves local injectivity. For a signed lift upstairs, z·g is outside the projective translation subgroup: a nonzero integral lower-left entry of g is too small to become zero modulo n, and an upper triangular integral g has diagonal ±1, which becomes the mixed scalar ±u after multiplication. Every projected geodesic to such an element uses s, so both signed lifts have exactly the same registered length by switching S and S⁻¹ at one occurrence.

## Counting possible conjugates close to a sphere

The space Γ is a locally finite hyperbolic Cayley graph: the modular group is the free product C₂*C₃, and in the standard generators it is the tree of hexagons described by the predecessor proof. Its sphere and ball cardinalities are bounded above by a constant times φʳ, with sphere cardinalities also bounded below by a positive constant times φʳ for r≥1, by the exact Fibonacci growth formula there. Fix a thin-triangle constant δ, enlarged to a positive integer.

The bi-infinite repetition of the eight-letter block for B gives an invariant geodesic line L. Indeed ∥Bᵐ∥₂=α^(8m) implies |Bᵐ|≥8m−1, and the standard mod-two sign homomorphism forces this length even. The displayed block supplies the matching 8m. Any shortcut on the repeated line would shorten a path between two sufficiently far powers. Each translate of L carries conjugates of B^(−j) acting by a translation of D. Put L_h=P L when h=P B^(−j) P⁻¹. Every vertex lies on at most eight such marked lines with a specified translation h, counted by its eight positions in one period: if x=P Bᵏw_i with w_i a prefix of the block and i in {0,…,7}, then h=xw_i⁻¹B^(−j)w_i x⁻¹.

For completeness, if A is such a line and b translates it by D, then

    D + 2 dist(x,A) − O(δ+1) ≤ d(x,bx),     D ≤ d(x,bx).

The second inequality follows by iterating b and comparing with points on A, then dividing by the number of iterates. For the first, take a nearest vertex p on A, set q=bp, and take a midpoint m on [p,q]. A point of [p,q] more than 4δ+2 from both ends must lie within 2δ of [x,bx] by the thin-quadrilateral property: if it were near [x,p], nearestness of p would put that point within 4δ+2 of p, and likewise at q. In a triangle x,p,m the point of [p,m] at distance 2δ+2 from p must lie within δ of [x,m] by the same nearestness argument. It follows that d(x,m)≥d(x,p)+d(p,m)−4δ−3. Apply this also from bx and add using the closeness of m to [x,bx]. This proves the estimate whenever D>8δ+6. We only need large j. The finitely many smaller D admit only finitely many pairs (r,a) under the radius restriction, so they can be absorbed by increasing K.

It follows that the number of possible h=P B^(−j) P⁻¹ at length D+s is at most K₁ φ^(s/2), uniformly in s≥0 and large j. Its line meets the identity ball of radius s/2+O(δ+1), and each vertex there accounts for at most eight marked translations. This bound is independent of D.

For a fixed such h, let |g|=r and d(g,h)≤D+a. Then the Gromov product (g|h)₁ is at least (r+s−a)/2. On a fixed geodesic [1,h], take the vertex at depth max(0, floor((r+s−a)/2)−2δ−2). It is within δ of [1,g] when that depth is positive. Indeed any point of [g,h] is at distance at least (g|h)₁ from the identity by adding the two triangle inequalities, so the indicated earlier vertex cannot lie within δ of [g,h]. Thin triangles give the assertion. Hence g lies in a ball of radius (r−s+a)/2+O(δ+1) about that specified vertex. There are at most K₂ φ^((r−s+a)/2) possibilities. The triangle inequality forces 0≤s≤r+a. Multiplication by the count of h and summation in s gives the stated bound.

The argument combines an integral conjugacy classification with the geometry of the fixed modular group. The exact arithmetic family and the norm bound appear in exact-central-distances.md; the predecessor proof of the Fibonacci sphere formula is in W03's theory/STRUCTURE.md. For background on the free-product presentation see Gabor Wiese, *Modular Forms of One Variable II*, §4 (https://math.uni.lu/~wiese/notes/MFII.pdf), and for hyperbolic Cayley graphs see Clara Löh, *Geometric group theory, an introduction* (https://loeh.app.uni-regensburg.de/teaching/ggt_ws1011/lecture_notes_old.pdf).
