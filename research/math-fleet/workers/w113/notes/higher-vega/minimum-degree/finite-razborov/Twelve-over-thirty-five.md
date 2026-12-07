# Five physical half policies at minimum degree 12n/35

Every triangle-free graph on n>0 vertices with chromatic number at least four and minimum degree at least 12n/35 has floor(n/2) vertices spanning at most (118/6125)n² edges. The margin below n²/50 is 9n²/12250. This is a finite consequence of the original Grötzsch-marking lemmas and an integer bilinear certificate. The exact 29-vertex equality graph and the more general independence lemma are documented in [Exact-finite-routing.md](Exact-finite-routing.md).

## All physical capacities as a convex mixture

Pass to a maximal triangle-free completion and use the canonical Proposition 3.7 and Lemma 3.1 to get the same eleven marks. Let w=(3,3,3,3,3,2,2,2,2,2,4), let A be the template adjacency matrix, and let C=10 A⁻¹ as in the original packet. Every physical vertex has an independent mark pattern ρ. Identify the eleven patterns of weight 10 with the neighborhoods of the eleven template sites. Let m_i be the count at tight type i, b_ρ the count at each other independent pattern, and d_ρ=10−w(ρ)>0. The 92 non-tight classes include the empty pattern.

Fix e=2n/35. Put h_j=29 deg(mark j)−10n+e. These eleven numbers are nonnegative at the stated minimum degree. Computing the same total by vertices and by mark columns gives

    Σ_j w_j h_j = 29 (e − Σ_ρ d_ρ b_ρ).

The nonnegative convex coefficients are λ_j=w_j h_j/(29e) for the eleven surplus generators and λ_ρ=d_ρ b_ρ/e for the 92 row generators. Their sum is one. An optional zero-excursion generator has coefficient zero.

Measure mass in units n/29. The tight capacities of surplus generator j are
w_i+(2/35)(29 C_ij−w_i w_j)/(10w_j). It has zero bad capacity. The tight capacities of row generator ρ are w_i+(2/35)(−29 Σ_{j∈ρ} C_ij−w_i d_ρ)/(10d_ρ). It also has 58/(35d_ρ) units in its own bad class. All 104 vectors have nonnegative entries and sum 29. The convex mixture exactly recovers the actual capacities of every physical class. For the tight components multiply the eleven marked degree identities by C. For each bad component its only nonzero contribution is its named generator. Thus zero-capacity types and zero masses of particular generators are included.

Two original vertices at adjacent positions have disjoint marking patterns, by triangle-freeness. On pattern coordinates use the nonnegative symmetric relation B which allows an ordered pair when the two masks are disjoint. It conservatively allows the self-pair of the empty pattern. This is an upper bound for real physical edge cost, including any edges inside the empty-pattern class.

## Finite witnesses

Each generator has five choices of half in the 11 tight classes and its one possible bad class. The baseline full-set / pivot pairs are (1037,5), (1050,6), (1045,7), (1035,8) and (1046,9). The plan records all final integer occupancies. Feasibility checks do not rely on the greedy method which selected those numbers.

For each generator a write D_a for its stored integer denominator, so the total raw supply in its twelve slots is 29D_a. Each of the five occupation vectors has raw mass 29D_a/2 and lies within the actual supply. For every pair a,b, the arithmetic certificate checks

    6125 Σ_r Σ_(i,j with disjoint masks) occ(a,r,i) occ(b,r,j)
      ≤ 118 · 10 · 841 · D_a D_b.

These are 5,460 unordered generator pairs, equivalently 10,816 ordered pairs by symmetry. The largest ratio occurs between the two non-tight masks 676 and 360, with exact average unordered density 118/6125. The calculations verify 520 feasible halves and 6,240 physical box bounds. The purported equality refers to the mixed numerical certificate; no equality claim is made about the physical graph optimum at 12/35.

Use the identical coefficients λ for each witness row. Mixture commutes with the total mass and respects all capacities. Bilinearity expands its cost as the sum of the mixed costs with coefficients λ_aλ_b. Averaging over five rows and dividing ordered costs by two proves that one actual row has unordered density at most 118/6125. The existing native-accepted generic theorem for this step is VegaMixture.exists_half_of_ordered_pairs in worker transport/convex/GraphBilinearTransfer.lean. Its relation argument admits loops and only requires decidability.

Assign each selected physical class mass uniformly among that class's vertices. The physical cost is at most the mask-relation cost above. Starting from this physical fractional half, vary two fractional coordinates oppositely until one reaches a bound. The unordered quadratic is concave along the segment because the coefficient of the square is minus the edge indicator. At least one endpoint costs no more. Iterate to leave at most one fractional physical vertex. If n is odd delete its half unit. This gives the claimed original vertex set. A half in the maximal completion also meets the bound in the original graph.

## Verification state

The independent JavaScript replay uses exact integer comparison and confirms the maximum rational value. GrotzschTwelveCertificate.lean gives ordinary Lean kernel computations for coverage, all literal source-bound capacities/rows and every ordered pair. Its coefficients are derived from the same independently certified integer matrix. A native verdict for these new modules is pending. No additional hosted job has been started for this packet.

Run `node verified-jin-twelve.mjs` in the packet directory to replay the input and all output comparisons.
