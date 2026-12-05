# The exact quadratic field of the near-extremal modulus spectrum

Write λ=(11+3√13)/2, L_j=λ^j+λ^(−j), F=ℚ(√13), and set n_j(θ)=⌊θL_j+1/2⌋ for θ>0. Let h∞ and h_n be the sphere cardinalities in the integral and reduced modular Cayley graphs, respectively, for either the projective or the original signed generators.

**For every real θ>0 and every fixed integer b, both the ball deficit and the sphere deficit at radius 8j+b and modulus n_j(θ) are eventually quasipolynomials in j. For every θ outside the single quadratic field F, all four deficits eventually vanish.** This includes transcendental centers and real quadratic centers outside F such as √2, even when their squares are rational.

More generally, with H fixed, the compact, countable upper-box-dimension-zero set of possible limiting relative scales n/L_j for a collision by radius 8j+H lies in F itself. Every positive center outside F has a whole relative neighborhood with eventual exact injectivity at this radius. If θ is algebraic and θ∉F there are effective γ>0,C such that the original signed and projective balls are still injective through 8j+γ log(j+1)−C, uniformly when |n−θL_j|≤M L_j^{1−η} for fixed M,η>0.

## Read an actual entry difference at both physical endpoints

Let a≤n/L_j≤b₀ on any fixed positive annulus, and consider a genuine radius-(8j+H) collision. Choose shortest integral spellings g,y for distinct physical projective endpoints, their signs chosen so g and y agree modulo n. The same argument applies to two colliding original signed endpoints; they are distinct projectively because ±I differ mod n for n>2. In either case some entry of g−y is a nonzero multiple k n. The sign of k is immaterial and 1≤|k|≤exp(C(H+1)), since both matrices have entries of size at most α^(8j+H+1)=O(λ^j α^H). Here α=λ^(1/8).

The joined circular spelling for gy⁻¹ has spectral radius ≥n²−3, length at least 16j−C, and at most 16j+2H. Both original spellings thus have length between 8j−C−H and 8j+H. The bounded-defect splitting 06c13196c28a7ca756e63f8680d3df13bcc87d01 applies to this actual joined word. Cutting at the original endpoints leaves each integral endpoint with O(H+1) exceptional letters/pieces and otherwise powers of the eight-letter extremal phases (take inverses for the reversed spelling). Absorbing partial periods costs only O(H+1) letters. All full phase matrices are bounded integral conjugates of B or B⁻¹ up to sign, with eigenvalues λ,λ⁻¹ after fixing sign. The sum of full periods of **each individual endpoint** differs from j by O(H+1), by the individual length bound above.

Apply the polynomial expansion in 5267fa45ca0bf2a787289e657e5cfe8541954aab to each *entry* of the two physical endpoint matrices, normalizing now by λ^j instead of λ^(2j). Their chosen difference gives

    k n λ^(−j) = f(λ^(−2e_1),…,λ^(−2e_t))

with a multiaffine f over F, t=O(H+1). The real coefficient sums in both embeddings and the common algebraic-integer denominator are bounded by exp(C(H+1)). This follows by taking the two disjoint parameter sets from the two matrices and subtracting their entry polynomials. For fixed H there are finitely many forms f and finitely many possible nonzero k. The closed parameter set D={λ^(−2e):e≥0}∪{0} is contained in F. Every limiting n/L_j is therefore in the compact countable union of finitely many f(D^t)/k, all lying in F. The logarithmic covering estimates in 5267fa45 show these compact sets have upper box dimension zero.

For algebraic θ∉F, the same ordered-exponent truncation proof now uses kθ instead of kθ². Every truncated value Y is in F, so kθ−Y≠0 for the actual nonzero k. Clearing denominators in F(θ) gives the lower bound exp(−C_θ(H+1+Σ_small e_i)) from its nonzero algebraic integer norm. The true left side differs from kθ by at most exp(C(H+1)−c_η j) for the moduli in the statement. The sum of all exponents e_i is 2j+O(H+1), one j from each endpoint. Keeping successive exponents only up to a sufficiently large constant multiple of H+1 plus the earlier sum, exactly as in 5267fa45, proves that a collision requires j≤exp(C_θ(H+1)). This strengthens the earlier trace test, which saw only kθ² in the quadratic field.

## At quadratic-field centers, rounding is periodic after subtracting a trace

For θ∈F let θ' denote its conjugate. Choose an integer d≥1 with dθ an algebraic integer. The sequence p_j=d(θλ^j+θ'λ^(−j)) consists of integers and satisfies p_{j+2}=11p_{j+1}−p_j. Its pair of successive residues is periodic modulo d, since its companion matrix is invertible. Now

    θL_j = p_j/d + (θ−θ')λ^(−j).

In each residue class of p_j modulo d the rounding correction n_j−p_j/d is eventually a single rational constant. At an exact half-integer residue the perturbation has fixed sign, with the displayed round-up convention when it is identically zero. The same conclusion holds for ties-to-even by using residues modulo 2d. Consequently

    n_j = θ λ^j + θ' λ^(−j) + c_j

for an explicitly eventually periodic bounded rational c_j.

The complete endpoints and modular equality argument in d28919629a9677c881bf9a9d16baae7226ea6e85 now applies unchanged on each residue class. Candidate physical endpoints have finitely many word templates with exponents constrained by the linear radius bound. At that radius the entries are O(λ^j)=O_θ(n_j), so each congruence is a finite union of equalities of entry differences to bounded multiples of the displayed n_j. This gives sparse sums of powers of λ with fixed quadratic coefficients; multiplying by a fixed denominator clears them. Separating exponents at sufficiently large gaps via the two real embeddings makes all such equalities Presburger predicates. Lexicographically choosing one template per integral endpoint or finite image realizes the ball deficit as a difference of finite Presburger fiber counts, eventually quasipolynomial by Woods's counting theorem cited and checked at d28919629a9677c881bf9a9d16baae7226ea6e85. Subtract the adjacent ball deficit for spheres. Residue classes combine into a single eventually quasipolynomial sequence. If θ∉F, the preceding physical entry argument gives the identically zero eventual sequence. These two cases exhaust all positive real θ.

For the dense explicit θ_{m,k} in f6944aad7b1fae5d65a9747317b9aa7c78561f7d, the true first collision τ(n_j) differs from 8j by a bounded amount on both sides. There are only finitely many candidate offsets and at each offset its ball deficit is eventually quasipolynomial. On each residue class a nonzero polynomial has only finitely many roots, so τ(n_j)−8j itself is eventually periodic. This yields infinitely many exact periodic collision patterns in the original group while leaving the unrestricted middle unimodality question open.
