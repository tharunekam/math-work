# Four-label mixing for folded Bose–Chowla triples

Worker w34, Erdős 241. This written finite-field argument supplements the signed-quotient manuscript (Git blob ecd3364c8de53cc81694fd6218d91d298d6df954). It improves the leading constant for B3 subsets of this particular modular family. A separate last section gives a weaker bound for the canonical integer representatives, taking account of carries. Neither statement bounds arbitrary integer B3 sets.

Let q be an odd prime power, θ of degree three over F_q, m(X) its monic minimal polynomial and M=(q³−1)/2. Fix a generator of F_(q³)^×. The labels are the discrete logarithms of θ−x, x∈F_q, reduced mod M. They are distinct since θ−x=±(θ−y) implies x=y or 2θ∈F_q. For retained U⊂F_q write α=|U|/q and δ=1−α. Use the uniform ordered split-pair ensemble

    f=∏_(i=1)^3 (X−x_i),   g=∏_(i=1)^3 (X−y_i),   f+g=2m.

The base manuscript proves that its cardinality is q³+O(q^(5/2)) and the law of any two distinct slots has total variation O(q^(−1/2)) from two independent uniform labels. Its discriminant proof works in every odd characteristic. Positions may repeat within each triple. Since m is irreducible, the two triples cannot share a root. In the modular B3 case they cannot both consist of retained labels.

## A four-label product estimate with power saving

For any subsets D₁,D₂,D₃,B of F_q, let Z be the number of (x₁,x₂,x₃,b) in their product satisfying ∏(b−x_i)=2m(b). Uniformly in those sets,

    Z = |D₁||D₂||D₃||B|/q + O(q^(11/4)).                                 (1)

Only nonvanishing of the right-hand side for every b matters here; it may be replaced by any nonzero function of b. Extend every multiplicative character by zero at zero, including the principal character. For given b let S_i(b,χ)=Σ_(x∈D_i)χ(b−x). Multiplicative character orthogonality expresses the count as the product of the three S_i times the inverse target character, summed over χ and divided by q−1. The principal term differs from |D₁||D₂||D₃|/q by O(q) per b, since a zero offset deletes at most one summand in each factor. By Parseval and Cauchy on the character group the absolute nonprincipal remainder is at most

    √(|D₂||D₃|) max_(χ nonprincipal) |S₁(b,χ)|.

For each b∈B choose a character χ_b attaining the maximum. The vectors v_b(x)=χ_b(b−x)/√q in ℓ²(F_q) have norm at most one. For b≠b′ they have pairwise inner product of modulus at most 1/√q. Indeed an affine change of x turns the sum into a Jacobi sum of two nonprincipal characters times a harmless phase. For nontrivial product the Jacobi sum has modulus √q: using any nontrivial additive character, expand the product of its two Gauss sums and group by the sum of their arguments, giving J=G(χ)G(ψ)/G(χψ). The standard one-line orthogonality computation of |G(χ)|² gives q. For trivial product the substitution u=x/(1−x) gives modulus one for the unnormalized Jacobi sum.

The Gram operator bound by maximum absolute row sum gives

    Σ_(b∈B)|S₁(b,χ_b)|² ≤ q |D₁| [1+(|B|−1)/√q].

Cauchy over b therefore bounds the sum of the maxima by √2 q^(7/4), for q≥2. After the remaining factor √(|D₂||D₃|) this proves (1), including an explicit upper contribution √2 q^(11/4) before the absolute O(q²) principal-term correction. The empty B case is immediate.

In the split ensemble, if y₁=b then f(b)=2m(b). Every quadruple counted by (1) has at most two ordered completions for y₂,y₃, since one root of the fixed monic g has already been specified. Thus any three-on-one-side, one-on-the-other product event has probability at most twice its four independent uniform probabilities multiplied together, plus O(q^(−1/4)), uniformly in the four sets. Interchanging f,g gives the analogous orientation. This is an upper domination statement; the remaining quadratic need not split.

## Two elementary cardinality certificates

Let I,J count the deleted labels, with slot multiplicity, on the two sides, and T=I+J. Pair uniformity gives, up to O(q^(−1/2)),

    E T=6δ,   E[I(I−1)+J(J−1)]=12δ²,   E IJ=9δ².

For modular B3, T≥1, so (T−1)(T−5)/5≤1_(T=6). The four-label bound gives P(T=6)≤2δ⁴+O(q^(−1/4)). Consequently 1−6δ+6δ²−2δ⁴≤O(q^(−1/4)). Its first positive zero is between 0.210199938404 and 0.210199938405, and α≤0.789800061596+O(q^(−1/4)). This already strengthens the base coefficient-one estimate.

A stronger certificate uses the distribution of which side contains the deletions. For k=2,3 set C_k=[1_(I=k)J+1_(J=k)I]/6. This is the conditional probability that a uniformly chosen side has exactly k deleted slots and a uniformly chosen slot on the opposite side is deleted. By (1) and the completion bound,

    E C₂ ≤ 6δ³(1−δ)+O(q^(−1/4)),     E C₃ ≤ 2δ⁴+O(q^(−1/4)).

For I+J≥1 the following pointwise inequality holds:

    12−12(I+J)+4[I(I−1)+J(J−1)]+11IJ ≤ 36 C₂+126 C₃.                       (2)

In lexicographic order (0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(2,2),(2,3),(3,3) the nonnegative right-minus-left slacks are respectively 0,4,0,1,0,0,0,10,39. The assertion is symmetric. Taking expectations and dividing by three gives

    P(δ)=4−24δ+49δ²−72δ³−12δ⁴ ≤ O(q^(−1/4)).

The polynomial is strictly decreasing on [0,1], since −24+98δ−216δ² is already strictly negative for real δ. Rational substitution brackets its unique positive zero d₀ between 0.242004404160 and 0.242004404161. The derivative is bounded away from zero on [0,1]. Therefore

    |U|/q ≤ 1−d₀+O(q^(−1/4)) = 0.757995595839… + O(q^(−1/4)).

For the cyclic modulus M this gives limsup |U|³/M ≤ 2(1−d₀)³ = 0.871023841254… and limsup |U|/M^(1/3)≤0.955014606926…. No optimality claim for this certificate or true family size is made.

## A bound with actual integer carries

Now retain the least representatives a_x∈[0,M−1] of the compressed labels and suppose only that {a_x:x∈U} is B3 as integers. Put H_x=a_x/M. In every split-pair configuration the carry Δ=Σ H_(x_i)−Σ H_(y_i) is an integer. If T=0, this integer is nonzero, since otherwise there would be an actual three-sum collision of distinct multisets. In particular 1_(T=0)≤Δ². Inequality (2) holds with the additional term 12·1_(T=0) on its right for all I,J.

The second moment of the carry is at most 1/2+O(q^(−1/2)). To see this, pair uniformity and cancellation of the six signed means give E Δ²=6 Var(H_uniform)+O(q^(−1/2)). Katz's estimate bounds |q⁻¹Σ_x exp(2πin a_x/M)| by 2/√q whenever M does not divide n, because the corresponding character of F_(q³)^× is nonprincipal and θ generates the cubic field extension. The absolutely convergent Bernoulli series (t−1/2)²=1/12+(1/π²)Σ_(n≥1) cos(2πnt)/n², for 0≤t≤1, then gives Var(H_uniform)≤E(H_uniform−1/2)²≤1/12+O(q^(−1/2)+M^(−2)). The terms n divisible by M have total weight O(M^(−2)). Primary estimate: N. Katz, “An Estimate for Character Sums,” Journal of the American Mathematical Society 2 (1989), theorem 1, https://web.math.princeton.edu/~nmk/old/estcharsums.pdf .

Consequently the interval variant yields P(δ)≤2+O(q^(−1/4)). The corresponding increasing cardinality bound is |U|/q≤0.898974403924…+O(q^(−1/4)), from the root of 2−24δ+49δ²−72δ³−12δ⁴. This bounds subsets of the specified canonical folded family only. It is weaker than the modular result precisely because nonzero carries may protect both triples from colliding in the integers.
