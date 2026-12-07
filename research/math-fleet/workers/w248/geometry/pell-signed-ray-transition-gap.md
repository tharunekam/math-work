# The signed pure-translation transition lags the first far exponent on almost every sharp Pell index

Let B=[[10,3],[3,1]], nⱼ=(Bʲ)₁₁+(Bʲ)₂₁ and kⱼ=(nⱼ−1)/3. There is an absolute c₀>0 such that, apart from O(exp(√log J)) indices J≤j≤2J, all signed translations of circular exponents |t|≤Kⱼ=floor(16j+c₀ log log j) have their exact integral distances,

    d(Tᵗ)=|t|,        d(−Tᵗ)=|t|+2.

No nontriangular integral lift of +Tᵗ has projective word length ≤|t|+1. Meanwhile the same level has the distant exponent kⱼ in its original ball of radius 16j+1, with both signs, for every j≥2. Thus two actual marked thresholds separate by an unbounded amount along almost every index of this explicit family: the first radius at which there is a translation of circular exponent greater than its radius is ≤16j+1, but the first small circular exponent admitting a nonpure competing spelling within its length plus one exceeds 16j+c₀ log log j−1.

If Pₙ(z) and Hₙ(z) count the genuine full signed and projective sphere populations, respectively, at every such good level

    Pₙ(z)−2Hₙ(z) ≡ −1−2z−z²  mod z^(Kⱼ+1).

Thus gₙ(d)=2hₙ(d) simultaneously for 3≤d≤Kⱼ, including the ranks after far nonpure translations have entered. All consecutive comparisons between these signed ranks are identical to the corresponding genuine projective comparisons. This statement does not order those projective middle ranks.

The signed translation and polynomial assertions, apart from the explicit far-point upper bound, also hold for any fixed positive integral Pell trace-linear sequence nⱼ=Aλʲ+A′λ^(−j)+c of pell-sparse-modular-equality.md, with a positive constant and implicit constants depending on the sequence.

## A short competitor puts the index in a narrow interval

Let J≤j≤2J and consider D=16j+h+O(1) with h≥1, eventually h a sufficiently small multiple of log log J. Choose the matrix sign of a nontriangular integral competitor W so that W≡Tᵗ mod nⱼ and suppose |W|_projective≤|t|+1 with |t|≤16j+h. The sharp uniform nonpure translation bound nⱼ²≤20α^(|W|+1)+2 from 7cfe50fb0a9c5f1d220ff6ce4694407abf0d5db7 works for this projective spelling, since it has a rotation and both signed lifts are available. As nⱼ≈α^(8j), it follows that

    16j−O(1) ≤ |t| ≤ 16j+h.

One value of |t| therefore accounts for only O(h+1) indices throughout the entire dyadic interval.

## How many different small exponents can occur throughout the interval?

The actual exceptional cusp-count proof 0f8561abc8a1dce0f0e09ed27c121ab474a2e098 gives norm defect O(h+1) for W. Choose its projective spelling at the indicated length. There are at most C(h+1) exceptional letters separating intervals of the optimal eight-letter period, including the bounded end corrections. The number of types of compressed words is exp(O(h+1)): encode the ordered exceptional letters, their separators, the phases, and fewer than eight partial-period letters per interval. There is no choice of j-dependent interval length in this template count. Each actual upper-right entry F in a template is a sum of at most exp(O(h+1)) terms a λ^v. Indeed a full phase is, up to orthogonal integral factors and sign, B or B⁻¹, and its diagonalization has two fixed eigenprojectors; choose one at each of O(h+1) blocks. The entry coefficients in both real embeddings and a common positive integer denominator are at most exp(O(h+1)), by multiplying fixed matrices and fixed eigenprojector denominators. There are integer exponents |v|≤2j+O(h+1), from at most (16j+h)/8 complete periods in the word.

For h≤log log J these exponents have magnitude at most 3j for sufficiently large J. At most two rounds of the algebraic fold in 8e7e8e68f99ecb7c85ea238c5487d77991194f02 bring them all into [−j,j]. The number and heights of the resulting terms and the total clearing denominator D₀ remain exp(O(h+1)). Since F≡t mod nⱼ, the bounded remainder must be nⱼ z+D₀t for some z∈ℤ[λ]. In both embeddings its absolute value is exp(O(h+1))nⱼ, hence z has both embeddings bounded by exp(O(h+1)). Subtract nⱼ z using the fixed Pell formula. The result is that D₀t is an integer represented by at most exp(O(h+1)) powers of λ, each with an algebraic-integer coefficient bounded in both embeddings by exp(O(h+1)); clear the one fixed level-form denominator if necessary. These bounds are uniform across all templates and all J≤j≤2J. Different patterns formed during folding cause no issue: in the estimate below each term and its coefficient may be counted independently.

Use the two-embedding small-integer lemma of pell-sparse-modular-equality.md. Here the sum has at most m=exp(O(h+1)) terms, and the ℓ¹ coefficient bounds in both embeddings are exp(O(h+1)). Its size is at most D₀(32J+h)=O(J exp(O(h+1))). The gap cutoff of the lemma is O(h+1), so after removing zero clusters there is a sublist with exponents of absolute value at most

    O(log J + (h+1)exp(O(h+1))).

Take h≤c₁ log log J with c₁>0 sufficiently small. This last upper bound is O(log J). The ring ℤ[λ] has only exp(O(h+1)) elements of the allowed coefficient height, by its two-dimensional lattice embedding. Thus, allowing every coefficient independently and all possibilities for D₀, the total number of possible integer values t throughout this dyadic interval is bounded by

    exp( exp(C(h+1)) (log log J + h+1) )

for a fixed C. Decreasing c₁ if necessary makes this, even after multiplication by O(h+1), at most exp(√log J) for large J. Use c₀ strictly below c₁ to accommodate log log j uniformly on [J,2J]. The claimed exceptional-index estimate follows.

## The two original central signs and the full polynomial

On every remaining level, if a projective spelling of length ≤|t|+1 reduces to the image of Tᵗ, its signed integral endpoint after sign choice must be a genuine upper-triangular determinant-one lift. For |t|≤Kⱼ≪nⱼ/2 the only possible projective translation within that length is the given integral Tᵗ. In the integral four-mark group the distances to Tᵗ and −Tᵗ are |t| and |t|+2. The direct spellings realize each upper bound, so the modular distances agree exactly, including −I at t=0.

Every projective shortest spelling containing a rotation can be lifted with either sign and identical length by changing the first rotation sign. For an exponent of circular size >Kⱼ already seen at d≤Kⱼ every shortest projective spelling has such a rotation, since a pure spelling would be longer. For all other nontranslation points the same holds. The identity contributes −1+z² relative to 2H; each pair of pure exponents of circular size k≤Kⱼ contributes −2zᵏ+2z^(k+2) through the cutoff. This telescopes to −1−2z−z². The far kⱼ point at the same positive levels is the explicit genuine construction of 06f0acc9dffd9a4f21421881a273e6d6e4ac52c9.
