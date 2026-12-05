# Exact continuant criterion for a collision in the original congruence ball

Let α=((3+√13)/2)^(1/4) and Cₐ=((a,1),(1,0)) for positive integers a. Let r≥1 and n≥3 satisfy

    n>2r,       α^{2r}+α^{-2r}+2 < 2n².

Then the following three conditions are equivalent:

1. Two distinct elements of the radius-r integral projective modular ball have the same image modulo n.
2. Two distinct elements of the radius-r integral **signed** modular ball have the same image in the registered full SL₂(ℤ/n).
3. There are positive integers a₁,…,aₖ such that Σ(aᵢ+1)≤r and n=tr(Cₐ₁···Cₐₖ).

In particular the criterion applies at every n≥23 and every r≤⌊log_α n⌋+1. For the largest radius use α²<1.82 and n>2(⌊log_α n⌋+1) from n=23 onward. For n=23,24 this follows from α¹¹>24. For n≥25 use α^{(25−2)/2}>25 and √α>26/25 for induction. At the earlier baseline radius, the positive-gap argument specializes to the Pell sequence in geometry/sharp-injectivity-dichotomy.md.

## A principal element in this window is an integral square

A collision produces a nontrivial principal projective word of length at most 2r. The cases of elliptic and parabolic words are excluded as in the sharp-injectivity note. For a hyperbolic integral matrix choose the overall sign so that tr K>2. Write K=εI+nX, ε=±1. The determinant gives tr K≡2ε mod n². The cyclic norm bound gives tr K≤α^{2r}+α^{-2r}. The positive nonzero integer tr K−2ε is below 2n² and divisible by n², so tr K=n²+2ε. Hence tr X=n, det X=−ε and

    X²=n X+εI=K.

Put J=((0,1),(1,0)). Conjugation by J fixes s and exchanges the two positive elementary shears. The proof below establishes the required invariance of stable length by explicitly counting cyclic sign changes.

## Stable length in the tree of native hexagons

Write PSL₂ℤ=C₂*C₃ with generators s and u=st. The positive elementary shears are L=su=t and P=su⁻¹=JtJ. A reduced positive word is a product of m pairs s u^{ηᵢ}, ηᵢ=±1. If it contains both signs and k cyclic changes of sign, its stable projective word length is exactly m+k. Stable length means lim |gʲ|/j. It is preserved under conjugation in PSL₂ℤ by the triangle inequality.

Here is a direct metric calculation. For an oriented entrance s-edge with endpoint distances x=|g| and y=|gs|, one has |x−y|=1 in the infinite graph. The other boundary arc of its outward hexagon has length five; at position j from g the distance is min(x+j,y+5−j). This follows from the Bass–Serre tree of faces, since the entrance s-edge separates the outward branch. For each successive positive letter, first switch endpoints by s. The following u brings the new distance pair to (x+1,x+2), whereas u⁻¹ brings it to (y+2,y+1). Indeed the four outside positions along the relevant arc from the switched root are u⁻¹s,u⁻¹,us,u. Reduced free-product form ensures the next face is outward at every step. Thus a positive sign costs one; a negative sign costs one after a negative and three after a positive. The endpoint difference records the last sign. Repeating a cyclic string gives m+2 times the number of cyclic positive-to-negative transitions, namely m+k, per period. For a constant-sign string the same stable formula gives m.

Conjugating by J sends s to s, u to u⁻¹, and interchanges every sign. It therefore preserves this stable cyclic length. This supplies the needed determinant-minus-one conjugacy invariance. It need not fix distances from the identity at finite length.

## Twisted cyclic reduction and positive continuants

PGL₂ℤ=PSL₂ℤ⋊⟨J⟩. Write X=VJᵉ with e∈{0,1}. Conjugating by a first free-product syllable moves it to the end, acted on by the automorphism θᵉ where θ(s)=s and θ(u)=u⁻¹. This preserves its factor. Whenever the first and last syllables belong to the same factor, the operation shortens the twisted cyclic expression. A reduced minimal expression with fewer than two syllables cannot have a hyperbolic square: the possibilities are Jᵉ, sJᵉ and u^{±1}Jᵉ, whose squares have finite projective order. A minimal twisted cyclic expression therefore alternates factors with even syllable count and can be rotated to

    V=(s u^{η₁})···(s u^{ηₘ}).

Its square has cyclic sign string η₁,…,ηₘ, (−1)ᵉη₁,…,(−1)ᵉηₘ. Define k as the number of sign changes along the first half including its twisted seam from ηₘ to (−1)ᵉη₁. Then k≡e mod 2, and the stable metric length of X² is 2(m+k). At least one change occurs, since the zero-change case is a pure shear and has parabolic square. Rotate the twisted string to a sign change and, if necessary, conjugate by J to begin with the positive sign. The lengths of the resulting k runs are positive integers a₁,…,aₖ with sum m. This gives

    X = (L^{a₁} P^{a₂} L^{a₃} ···) Jᵉ
      = (T^{a₁}J)(T^{a₂}J)···(T^{aₖ}J)
      = Cₐ₁ Cₐ₂ ··· Cₐₖ

up to projective conjugacy. The representative on the right has positive trace, so its trace is the positive value n. The stable length of X² is at most the length of the given spelling of K, even after the determinant-minus-one conjugation by the preceding metric comparison. Thus Σ(aᵢ+1)≤r.

Conversely, let X be such a continuant product. Its determinant is (−1)ᵏ, and Cayley–Hamilton gives X²=nX−(−1)ᵏI. It reduces to a scalar modulo n. The doubled positive run string has total translation length 2Σ aᵢ and 2k cyclic changes. Starting at a positive run, write each positive run as tᵃ and each negative run as s t⁻ᵃ s. There are k negative runs, giving an explicit word of length 2Σ(aᵢ+1). The matrix is hyperbolic since n≥3. The word contains rotations, so changing one chosen S to S⁻¹ gives the other central sign in the integral signed group without changing the length. One sign is a genuine nontrivial signed principal matrix. Cutting the word into two pieces gives a signed collision; projection gives the projective collision as well. Conversely a signed collision gives distinct projective endpoints since ±I have different reductions at n≥3.

## The orientation-reversing extremal family

For every k≥3 put nₖ=tr(C₃ᵏ)=βᵏ+(−β⁻¹)ᵏ, β=α⁴. Cayley–Hamilton gives Bᵏ=C₃^{2k}≡−(−1)ᵏI mod nₖ. Its spectral radius is exactly α^{8k}. Since the least possible competing hyperbolic principal spectral radius is ≥nₖ²−3, a word of length ≤8k−1 cannot realize it (α^{8k−1}<nₖ²−3 for k≥3). Parabolics cost ≥nₖ>8k. Thus the principal systole is exactly 8k in both metrics, and the first exceptional sphere is 4k. Even indices recover the previous family n=119,1298,14159,…; the odd indices start with n=36,393,4287,…, where 4k is one step beyond ⌊log_α nₖ⌋.

This applies only to the early injectivity transition. The root assertion about all later adjacent sphere comparisons is still open.
