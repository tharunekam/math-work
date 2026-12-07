# Modular comparison of sparse quadratic-unit powers at arbitrary fixed linear radius

Put λ=(11+3√13)/2, λ′=λ⁻¹. Let nⱼ=Aλʲ+A′λ^(−j)+c be a positive integer, with fixed A∈ℚ(√13), A>0, its conjugate A′ and fixed integer c. If F(x,j) is any fixed finite sum of λ raised to integer linear forms in x,j, with fixed algebraic coefficients, assume every exponent has magnitude ≤Cj+C₀ on the prescribed Presburger parameter set. Suppose F takes values in ℤ[λ] there (in particular it may be an integer matrix-entry difference). Then the congruence

    F(x,j) ≡ 0 mod nⱼ ℤ[λ]

is effectively Presburger. There is no restriction that |F| be O(nⱼ); any fixed power of nⱼ is permitted by the exponent bound. This applies to entrywise equality of actual reduced matrices represented by bounded templates of marked eight-letter phases at any fixed linear radius. It extends the bounded-remainder and midpoint comparisons in pell-collision-quasipolynomials.md and rational-target-quasipolynomials.md.

## Folding an exponent through the exact level

Use a fixed positive integer f with a=fA,a′=fA′∈ℤ[λ]. Write D=|aa′|, σ=sgn(aa′). For e>j the exact identity is

    D λᵉ = nⱼ σ f a′ λ^(e−j) − c σ f a′ λ^(e−j) − σ(a′)² λ^(e−2j).

For e<−j apply the conjugate identity, with a and a′ swapped, and shifts e+j,e+2j. Each application replaces a remainder exponent of magnitude bigger than j by exponents of magnitude ≤max(j,|e|−j). Multiply already acceptable terms by D in the same round. Testing e>j, e<−j or |e|≤j uses only linear inequalities. After a fixed number of rounds, independent of the parameters, one has

    D₀ F = nⱼ Q + R

with a fixed positive integer D₀ (including any fixed initial denominator), Q an integral-coefficient sparse exponential sum, and R another such sum whose exponents all lie in [−j,j]. Both real embeddings of R have magnitude O(nⱼ). For nⱼ|F it is necessary and sufficient that R=nⱼ h and Q+h≡0 mod D₀ℤ[λ]. Only finitely many h∈ℤ[λ] are possible because both of its real embeddings are bounded and the order is a lattice in its Minkowski embedding. For each h, the test R=nⱼ h is a sparse exponential equality and is effectively Presburger by the gap lemma in pell-collision-quasipolynomials.md. The test modulo fixed D₀ is periodic in every exponent, since λ is a unit in that finite quotient ring. Keeping this last step handles even levels sharing primes with the cleared denominator. For an ordinary integer F, divisibility in the order agrees with integer divisibility, by the basis 1,λ.

The independent BigInt program verify-pell-sparse-modular-equality.mjs checks the exact folding identity and the full divisibility test against direct two-coordinate arithmetic for 4,109 cases, across three level sequences, positive and negative exponents through 9j, and nonunit cleared denominators. Thirteen cases would be incorrectly counted by testing only R≡0. For the third-translation nⱼ use f=39, a=5λ−8 and a′=47−5λ.

## Actual nonintegral cusp images

Fix primitive integral columns u,v. At dⱼ=16j+e for any fixed e, let Xⱼ(e) be the set of **distinct signed finite matrices** reached by an integral signed W with |W|≤dⱼ, Wv≡u mod nⱼ and Wv≠u over the integers. Then |Xⱼ(e)| is eventually quasipolynomial in j, effectively. So are the incremental counts |Xⱼ(e)∖Xⱼ(e−1)|. The analogous result holds for the projective image of the signed candidates. These are image counts in the actual congruence group; multiple integral lifts do not cause overcounting.

Indeed marked-cusp-sparse-window.md puts every contributing projective spelling in finitely many bounded-defect templates. Include its possible signed lift, tested via presence of a rotation; all the exceptional norms are large here. The exact integral inequality Wv≠u and the modular column equality are sparse-unit tests. The new folding test also compares all four entries of *two* full represented matrices modulo nⱼ. Keep the first valid encoding of each image in finite-template lexicographic order. Finite-fibre Presburger counting gives the asserted quasipolynomials. Membership in the original signed image and in its projective quotient are both handled by the appropriate simultaneous sign convention.

## Separating actual small translation exponents

For u=v=e₁ the exact integral solutions of length ≤dⱼ contribute precisely 2dⱼ+1 positive signed translations for large j. Some may also occur among the physical elements in Xⱼ(e). There is a constant M_e such that the number in this intersection is O_e((1+log j)^M_e). Thus the number of positive translations reached within radius dⱼ is

    2dⱼ+1 + |Xⱼ(e)| − O_e((1+log j)^M_e),

where the last term represents a nonnegative count. In finite differences the analogous error can have either sign. This keeps the physical integral-ray overlap distinct from the count of nonpure lifts.

For each fixed template let F be its actual upper-right integral entry. A pure overlap requires F≡t mod nⱼ with |t|≤dⱼ. In the folding identity move D₀t to the remainder. Its two real embeddings are O(j), so the possible h with R−D₀t=nⱼh still range over a fixed finite set. Hence D₀t equals a sparse exponential sum with fixed coefficients, bounded number of terms and magnitude O(j) in both embeddings. There are only polylogarithmically many possible such rational integers, irrespective of the exponent variables.

For completeness, for each fixed list of algebraic integer coefficients let A₁ and A₂ bound the sums of their absolute values in the two embeddings. Choose a fixed K with λ^K>3A₁A₂. If the highest exponent exceeds log_λ(3A₂J)+mK for m terms and a rational-integer output of size ≤J, take the top cluster with successive gaps at most K. Its lowest exponent w exceeds log_λ(3A₂J). If that cluster is nonzero, after division by λ^w its conjugate magnitude is ≤A₂ and its absolute norm is a nonzero integer. Its contribution has absolute value at least λ^w/A₂. The lower clusters contribute at most A₁λ^(w−K)<λ^w/(3A₂), contradicting the output bound J. Therefore remove the zero cluster and repeat. Apply the conjugate argument to remove clusters of very negative exponents. The same integer now has an expression with a sublist of the fixed coefficients and every remaining exponent of absolute value ≤log_λ J+O(1). There are O((1+log J)^m) such expressions. Finite template choices, signs, and h preserve the estimate. This argument bounds actual distinct small exponents; it does not assert that the overlap itself must be a quasipolynomial.
