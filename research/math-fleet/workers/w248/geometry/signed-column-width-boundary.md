# Signed boundary inequalities for arbitrary projective-column width

Let p≥5 be prime, G=SL₂(F_p), and let A be a set of k projective points. For any X⊆{g:g(0)∈A} write m=|X|. Its true exterior ∂X is the union of all ordinary right-mark neighbors of X outside X. The same conclusions hold using just T,T⁻¹,S.

**Theorem.** With K=k(k−1)(k−2) and J=k(k−1)(p−1),
    
    |∂X| ≥ (4/3)m − 8K,
    |∂X| ≥ 3m − 6J.

The first gives original terminal descent for every prime-level terminal sphere of mass m≥24K, and the second for m≥3J. For a whole superlevel the exterior lies on the single immediately preceding layer. The estimates have no restriction on the number of matrices in a column direction. The sharp three-direction matching in the accompanying paper gives a better conclusion for small k and small masses.

Write I and II for the parts of X with g(∞) outside and inside A, and s,q for their sizes. On a right T-cycle the pole g(∞) stays constant. Write E_I,E_II for right-translation exterior sizes on the two sets of cycles. The s distinct points gS with g∈I have (gS)(0)=g(∞) outside A, and (gS)(∞)=g(0) inside A. Consequently

    |∂X| ≥ E_I + max(s,E_II).

**Translation path count.** On each cycle take the graph between occupied and unoccupied points with edges for a single T-step. Each component is a path, an isolated vertex, or an alternating cycle. A component contributes at most as many occupied as their outside neighbors unless the path has occupied endpoints, when its deficit is one. For an isolated occupied x both its cyclic neighbors are occupied, exhibiting the occupied positions 0,1,2 based at xT⁻¹. For any nontrivial deficient path orient the cyclic order so its successive positions are x, xT, xT², … with x and xT² occupied. The predecessor xT⁻¹ is occupied, else the path would extend. Thus the based positions 0,1,3 are occupied at xT⁻¹. The forward orientation is fixed by T (choose the initial, not terminal, endpoint), and different paths yield different initial vertices for either template. This reasoning includes cycles completely occupied, whose occupied vertices all have the first template. On either template the three inputs give distinct projective points when p≥5. Each ordered output triple in A gives at most one projective map by 3-point determination and at most two signed matrices. Each template therefore costs ≤2K even after summing over all cycles. In particular E_I≥s−4K.

For type II the two T-neighbor images each have q points. An overlap corresponds to one ordered pair x,xT² in II. A target discarded within II corresponds to x,xT or x,xT⁻¹ in II. For each of the three possibilities the inputs ∞,0 and j (j=2,1,−1, respectively) have distinct images in A. The charge is ≤2K per possibility. Thus E_II≥2q−6K. Bounding the maximum below by one third of s plus two thirds of (2q−6K) proves the first estimate.

**Two-input refinement.** For any distinct pair of projective inputs, there are at most J signed matrices for which both outputs are in A. Indeed SL₂(F_p) is transitive on ordered pairs of distinct projective points and its point-pair stabilizer has p−1 elements. To see transitivity choose spanning column vectors and scale one to make their determinant one. Apply the pair count to inputs 0,j for j=2,±1 to obtain E_I+E_II≥2m−3J. Similarly q≤J from inputs 0,∞. All s new rotation images from I are outside X, and they can overlap translation images only in the II pole sector, where there are at most 2q such images. It follows that |∂X|≥2m−3J+s−2q≥3m−6J.

A composite modulus reduction with kernel fibers cannot use these prime numerical constants without accounting for multiplicity. With maximum occupancy W per signed residue matrix, the usual projection layer-cake inequality gives |∂X|≥(4/3)m−8WK and |∂X|≥3m−6WJ: at threshold t apply the prime estimate to signed reductions occupied at least t times and sum; right marks are fiber bijections. The matching theorem itself lifts with zero additive loss.

These are conditional mechanisms for actual consecutive original ranks. They do not establish the unrestricted all-modulus unimodality assertion.
