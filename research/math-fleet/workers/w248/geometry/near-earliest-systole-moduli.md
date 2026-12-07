# Counting genuine levels with nearly earliest principal collisions

Put α=((3+√13)/2)^(1/4). In **every** sufficiently large dyadic interval [N,2N], for h→∞ with h=o(log N), the number of levels with a nontrivial projective principal relator of original length ≤2 log_α n+h is

    exp(Θ(h log((log N)/h))).

The same asymptotic-order count holds for the signed principal subgroup, and the lower construction satisfies both alternatives at once. Consequently the same counting scale describes first failure of injectivity in an original or projective integral marked ball of radius log_α n+h (rescale h by two and absorb integer rounding). The number is subpolynomial when h=o(log n), but becomes at least a fixed power of N whenever an arbitrarily small fixed positive multiple of log n is allowed as slack. The result refers to actual complete finite principal levels, and does not require local-to-global input on continued fractions.

The universal trace bound gives both systoles ≥2 log_α n−O(1). Indeed nontrivial hyperbolic W≡±I has trace ±2 modulo n², and the integral norm bound is ||W||≤α^(|W|+1). A nontrivial parabolic principal element is conjugate projectively to Tᵇ for nonzero b divisible by n, whose stable marked length is |b|; thus it exceeds the logarithmic range. Scalar integral identities are excluded. First ball collisions occur at ceil(systole/2): split a shortest integral kernel word into two balanced halves, and conversely join any two distinct integral points in a colliding ball.

## Upper bound over a whole dyadic interval

The above hyperbolic trace bound forces ||W||≫N². The normal-form sparsity argument in marked-cusp-sparse-window.md, also used in near-earliest-modulus-supply.md, bounds the common set of all candidate integer matrices of length L≤2 log_α(2N)+h by exp(O((h+1)log(2+L/(h+1)))). For each matrix split a fixed integral shortest spelling W=P Q⁻¹ into balanced halves. If W≡±I mod n, a nonzero entry of P∓Q is divisible by n. Its absolute value is O(N exp(O(h))), so there are at most exp(O(h+1)) possible n in [N,2N]. This gives the claimed upper bound for both sign conventions.

## Symmetric matrices make the traces have bounded multiplicity

Use B=T³ S T⁻³ S⁻¹=[[10,3],[3,1]], λ=α⁸, and the same positive defect words as in near-earliest-modulus-supply.md. At J positions put Wᵢ=B or TB, with exactly b exceptional blocks, and let W=W₁⋯Wⱼ. Here take J=floor((log_λ N)/4)−5(b+1), with 1≤b≤c log N for sufficiently small fixed c. The matrix W has integral marked length ≤8J+b. Its entries are comparable to λᴶ within factors between fixed constants and O((4/3)^b), since B≤TB≤(4/3)B entrywise. Set V=WWᵀ. Distinct positive W give distinct V: W'⁻¹W would be an integral rotation and positivity of both columns excludes the three nonidentity possibilities.

Consider U=TᵃV(Tᵃ)ᵀ and P=BᵗU. The trace Fₜ(a)=tr(P) is a positive quadratic in a, with positive coefficients and leading coefficient (Bᵗ)₁₁ V₂₂. If W has row slope between 3 and 13/3 in both columns, then V₁₂/V₂₂≤13/3 and V₁₁/V₂₂≤(13/3)². Positivity and the entry ratios of Bᵗ yield

    (Bᵗ)₁₁ V₂₂ a² ≤ Fₜ(a) ≤ (Bᵗ)₁₁ V₂₂ (a+6)².

Choose t largest with Fₜ(12)≤N. The recurrence B^(t+1)=11Bᵗ−B^(t−1) gives F_(t+1)(12)≤11Fₜ(12). As 60²>11·18², there is some 12≤a≤60 with Fₜ(a)≥N. Take the first such a. Since for a>12 every positive quadratic obeys Fₜ(a)/Fₜ(a−1)≤(a/(a−1))²<2, the actual n=tr P belongs to [N,2N]. Also t+2J≤log_λ N+O(1). Transposition costs only O(1) in the signed group since Wᵀ=S W⁻¹ S⁻¹. Therefore

    |P| ≤ 8(t+2J)+2b+O(1) ≤ log_α n+2b+O(1).

The identity P²=nP−I physically gives P²≡−I mod n and −P²≡I mod n. These hyperbolic integral matrices are nontrivial. Thus the projective systole is ≤2 log_α n+4b+O(1), and multiplying by the two-letter central element gives the same bound for the signed systole.

There are only O(b+1) possible t since Fₜ(a)≍λᵗ||W||² and the range of log norms for all chosen W is O(b+1). The number of values a is bounded absolutely. In a fixed (t,a), write Bᵗ=uₜ B−u_(t−1) I, with u₀=0,u₁=1,u_(t+1)=11uₜ−u_(t−1). Then gcd(uₜ,u_(t−1))=1 and uₜ=(Bᵗ)₂₁/3. The chosen fixed offset in J ensures tr U<uₜ for all the words in such a group: tr U≪(4/3)^(2b) λ^(2J), while uₜ≫N/((4/3)^(2b) λ^(2J)); increase the fixed offset if required for bounded constants. Thus equality of n forces equality of tr U by reducing the trace formula modulo uₜ and then equality of tr(BU).

Write U=[[x,y],[y,z]]. The two traces specify x+z and 9x+6y=tr(BU)−tr U. Substituting in xz−y²=1 leaves a quadratic in x with nonzero leading coefficient −13/4. Hence each n in the fixed group arises from at most two U, and hence at most two W. It follows that at least binom(J,b)/O(b+1) actual levels in every [N,2N] have a true signed principal collision by the given cutoff. Taking b=floor(h/6) proves the near-optimal count. The matching exponential order is on the logarithm of the modulus count; no leading constant for that logarithm is asserted.

The exact replay verify-near-earliest-systole-moduli.mjs checks determinant one, the squared principal residue, interval placement, dominance of the consecutive coefficients, and fixed-group trace multiplicities on 6,667 large integer inputs. In the J=32,b=3 example all 4,960 actual traces are distinct. These computations check the construction directly; the lower bound on the true first radius is the general trace estimate.
