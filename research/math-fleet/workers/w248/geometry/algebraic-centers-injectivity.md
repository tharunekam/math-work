# Relative accumulation of collision levels and an exact additional logarithmic window

Let B=[[10,3],[3,1]], λ=(11+3√13)/2, α=λ^(1/8), L_j=tr(B^j)=λ^j+λ^(−j), and F=ℚ(√13). All distances and reductions here use the registered s,t,t⁻¹ projective alphabet or the full original S^{±1},T^{±1} alphabet.

1. Fix a closed relative annulus 0<a≤n/L_j≤b and an integer H≥0. All accumulation points θ of n/L_j along j→∞ for which a nontrivial congruence collision occurs in the radius-(8j+H) ball lie in a compact countable set of upper box dimension zero. Each such θ satisfies kθ²∈F for some positive integer k bounded in terms of a,b,H. In particular every θ with θ²∉F has a whole open relative neighborhood without such collisions at all sufficiently large j. This applies to transcendental centers and to all real algebraic centers of degree greater than four.
2. Suppose θ>0 is algebraic and θ²∉F. For any fixed η>0 and M>0, any integer modulus satisfying |n−θL_j|≤M L_j^{1−η} has injective integral projective and integral signed balls through radius

       8j + γ log(j+1) − C,

   for positive effective constants γ,C depending at most on θ,η,M. In particular this holds for n=round(θL_j), for example with θ=∛2. Up to a bounded additive change the radius is log_α n+γ log log n. The statement concerns equality of the entire finite balls with their integral originals; hence every individual sphere through this radius has its exact integral size.

## Normalized principal traces

A projective collision yields, by joining the two spellings, a nontrivial congruence word V of length m≤16j+2H. The signed comparison reduces to this case for n>2. In both conclusions we may assume H=o(j), so for j large elliptics are excluded and principal parabolics, whose cyclic length is at least n, are excluded. Choose the overall sign to make the hyperbolic trace positive. Since V≡±I mod n, the determinant gives tr V = kn²±2, k≥1. Cyclic norm control gives ρ(V)≤α^m, so k≤exp(C(H+1)) and m≥16j−C on the chosen annulus. The norm defect m log α−log ρ(V) is at most C(H+1).

By the actual-spelling rigidity estimate 06c13196c28a7ca756e63f8680d3df13bcc87d01, deleting O(H+1) letters breaks the given spelling into stretches of the eight-letter optimal period. Absorb both partial periods at each cut into the deleted portions. Each remaining stretch is a nonnegative power B_i^{e_i} of one of eight bounded integral conjugates of B, with global signs absorbed once. All intervening integral words have total length O(H+1). There are t≤C(H+1) powers and E=Σe_i=2j+O(H+1).

Write B_i^{e_i}=λ^{e_i}(P_i+λ^(−2e_i)Q_i), where P_i,Q_i are fixed eigenprojectors with entries in F. There is a single fixed positive integer d such that all dP_i,dQ_i have algebraic-integer entries. Thus the normalized trace X=tr(V)/λ^(2j) is the value of a polynomial

    X = f(z_1,…,z_t),       z_i=λ^(−2e_i),

multiaffine in the z_i. The factor λ^{E−2j}, the signs, fixed conjugations, and intervening words are incorporated into f. Multiplying all its coefficients by d^t makes them algebraic integers. The sums of absolute coefficient values in both real embeddings of F are ≤exp(C(H+1)). This follows by expanding the product of t two-term matrix factors, bounding each projector norm uniformly in both embeddings, and bounding the product of the intervening matrix norms by a constant to the total deleted length. The bounded exponent E−2j costs a further factor exp(C(H+1)). All these constants may depend on the annulus.

## The limiting set

For fixed H only finitely many polynomials f, exponents E−2j, signs and k can arise. The compact set D={λ^(−2e):e a nonnegative integer}∪{0} contains every possible normalized parameter. It is countable, and for small ε its covering number by intervals of length ε is O(1+log(1/ε)): truncate the geometric sequence when it first falls below ε. The same bound to the power t holds for D^t in the max metric. Every f is Lipschitz on [0,1]^t. Its image of D^t is compact, countable and has upper box dimension zero. Importantly each element of this image is in F, including when some parameters vanish. Taking subsequences in the trace identity tr V=kn²±2 shows kθ²=f(z) in this image for some fixed k. The map x↦√(x/k) is Lipschitz on the range corresponding to our positive annulus. The finite union of these compact images has all stated properties. A point outside it has positive distance from it, giving the asserted open collision-free neighborhood for all sufficiently large j.

## Quantitative avoidance for algebraic centers

Put A=H+1. Reorder the indices by increasing exponent e_i (their position in f is recorded). If only a set S of small exponents is kept and the other z_i are replaced with zero, the resulting value Y lies in F. We have

    |kθ²−Y| ≥ exp(−C_θ(A+Σ_{i∈S} e_i)).

Indeed, it is nonzero since k≥1 and θ²∉F. In the fixed compositum F(θ), multiplying this difference by d^t and one fixed integer clearing the denominator of θ² gives a nonzero algebraic integer. Under every embedding its absolute value is at most exp(C_θ(A+Σ_S e_i)): λ is a unit and its conjugates are λ and λ⁻¹, the rational integer k is ≤exp(CA), and the coefficient-height bound was established above. Its nonzero integer norm now gives the stated lower bound in the chosen embedding, after division by the denominator. This estimate holds uniformly for every subset S and all admissible words.

In the original real embedding, if the first omitted exponent is e*, multiaffinity and the coefficient-sum bound also give

    |X−Y| ≤ exp(CA) λ^(−2e*).

The trace identity and |n−θL_j|≤M L_j^{1−η} give |X−kθ²|≤exp(CA−c_η j) for some c_η>0 and all sufficiently large j, using L_j/λ^j=1+λ^(−2j). Increase constants to absorb M. Now scan the ordered exponents, starting with S empty, and pick the first one with

    e* ≥ K(A+Σ_{i∈S} e_i),

where K is fixed large enough in terms of the constants in the two displayed bounds, so that |X−Y| is less than one third of the algebraic lower bound. Every exponent previously admitted to S was below that threshold, whence A+Σ_S e_i ≤ A(1+K)^t ≤ exp(C' A). If such a cut exists and j≥exp(C''A) for a sufficiently large C'', the bound on |X−kθ²| is also less than one third of the same lower bound. The triangle inequality is a contradiction. If no cut exists, the same recursion bounds E≤exp(C'A), whereas E=2j+O(A). This is again impossible for j≥exp(C''A). In particular any collision has H≥γ log(j+1)−C; shrinking γ or shifting C gives the asserted inclusive injectivity radius.

The proof uses neither an unproved gap conjecture for continued fractions nor the existence of a limit distribution. It extends the punctured interval for the particular center θ=1 (c0c66a2e4bb74b772bcfe3286120bc04cea67b61) to a distinct family of positive centers and arbitrary fixed initial offsets H.
