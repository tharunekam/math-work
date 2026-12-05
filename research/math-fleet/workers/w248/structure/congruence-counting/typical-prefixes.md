# Strict consecutive growth from typical integral prefixes

For the registered signed growth layers of SL₂(Z/n), one has gₙ(d+1)>gₙ(d) for every 0≤d≤c log n and every sufficiently large modulus n, for **any**

    c < 3/(4μ−log φ) = 5.0712412545…,
    μ = [Σ_{k≥1} φ^(−k−1) asinh(k/2)] / [Σ_{k≥1}(k+1)φ^(−k−1)]
      = 0.2681957427… .

Here φ=(1+√5)/2. The series expression is exact. This result strengthens the 4.2043 threshold in strict-growing-prefix.md. The product-matrix refinement in [geometry/lyapunov-prefix.md](../../geometry/lyapunov-prefix.md) gives strict growth for every c up to 5.3374 using a certified Lyapunov exponent bound. Its proof and integer enclosure are recorded in commits 59de2f44ca3c76f0bc1eb1c77922797126afeaf0 and cc3357f7442dd7f88ce505ad4551c2bdb141dffc. It also gives a power-saving relative approximation of all the projective spheres in the same range by their exact infinite modular group sizes. The proof works for every sufficiently large integer modulus, including nonsquarefree ones.

## A typical bound on the norm of integral elements

In Γ=PSL₂(Z), let s have order two and r₃=st have order three. The matrices R=sr₃ and L=sr₃² are respectively [[1,1],[0,1]] and [[1,0],[1,1]] up to projective sign. The free-product normal form writes any element as sᵉ W sᶠ with e,f∈{0,1} and W a positive word in L,R. Indeed a reduced nonempty alternating syllable word can be prefixed or suffixed by one s to make it a concatenation of sr₃ or sr₃². In the empty and single-letter cases one just uses W empty.

If W has N positive letters, its exact word length in s,t,t⁻¹ is N+2 times the number of L-runs (that is, N+2b when there are b maximal L-runs). To verify this, keep the distances (d₀,d₁) to the current s-edge endpoints as in scalar-escape-seven.md. Applying R gives (d₀+1,d₀+2); applying L gives (d₁+2,d₁+1). Thus each R costs one, and each L costs one after L or three after R or at the beginning of the word. This proves the formula. It follows that the length of sᵉ W sᶠ differs by at most three from Σ(k_i+1), the sum over the run lengths k_i. Types of successive runs alternate, and only the first type is a choice. Since ∥Rᵏ∥₂=∥Lᵏ∥₂=exp(asinh(k/2)), submultiplicativity bounds the norm of a word by the product of these factors.

Write p_k=φ^(−k−1); the identity φ²=φ+1 gives Σp_k=1. Fix v>μ. For t near zero put

    F(t)=Σ_{k≥1} p_k exp(t(asinh(k/2)−(k+1)v)).

The sums and derivatives converge absolutely near zero by geometric decay. We have F(0)=1 and F′(0)<0. Choose t>0 small with F(t)<1. By continuity one can also choose κ<φ with κ>1 sufficiently close to φ so that

    x=1/(κ exp(tv)) < 1,     Σ_{k≥1} exp(t asinh(k/2)) x^(k+1) < 1.

Summing over the ordered run lengths and two possible initial run types bounds Σ_{g∈Γ}∥g∥₂ᵗ x^|g| by a convergent geometric series, up to a fixed factor from sᵉ,sᶠ and the discrepancy of at most three. Hence the number of elements of length m with norm greater than exp(vm) is O(κᵐ). This is a count of different group elements. It requires no probabilistic independence for a chosen spelling of an endpoint.

## Removing endpoints with an atypical geodesic prefix

Fix a small ξ>0. Within the ball of radius R discard every element admitting a geodesic prefix of some length m≥ξR with norm greater than exp(vm). There are O(κᵐ) choices of the prefix element, and at most O(φ^(R−m)) possible suffix elements. Summing in m discards at most

    O(φᴿ (κ/φ)^(ξR))

vertices. This bound even allows all possible geodesics for each endpoint. For a retained element, every prefix p along every chosen geodesic satisfies

    ∥p∥₂ ≤ C exp(v|p|+ξR log α).

For long prefixes this is the moment bound defining retention. For short ones it follows from the uniform ∥p∥₂≤α^(|p|+1) bound in the preceding proof. The constant is independent of the radius and modulus.

Now take retained x,y in the ball with the same residue, and write y=Kx for a nonidentity congruence element of length ℓ≤2R. Draw the geodesic triangle with vertices 1,K,y using a geodesic to y and the translate by K of a geodesic to x. Thinness gives prefixes a of y and b of x with

    K=a e b⁻¹,    |e|≤2δ+1,    |a|+|b|≤ℓ+2δ+2.

For clarity, walk along [1,K]. Every vertex lies within δ of the first or of the second side, with the first and last vertices on the respective sides. Take either a vertex near both, or two consecutive vertices at the transition. Their nearby points on the sides are a and Kb, at distance at most 2δ+1, with the stated bound on the two prefix lengths. Enlarge δ by one if working with whole edges. In operator norm ∥b⁻¹∥₂=∥b∥₂ since b has determinant one. It follows that

    ∥K∥₂ ≤ C exp(vℓ + 2ξR log α).

This use of the two **prefixes** matters: their lengths sum to approximately ℓ even if x,y themselves are much longer.

## Bounding the number of retained collisions

Take R=O(log n) and n large enough that 2R<n. Nonidentity unipotent congruence elements cannot occur, by the previous proof. For any H above the necessary hyperbolic threshold (n²−2)/2, the number of candidates K of norm at most H is Oε(H^(2+ε)/n³) by the determinant/divisor count. Below the threshold it is zero. Thus the number of possible K of length ℓ arising from retained pairs is at most

    Cε n^(−3) exp((2+ε)vℓ + 2(2+ε)ξR log α).

For each K the ordinary midpoint ball-intersection estimate is O(φ^(R−ℓ/2)). Sum over ℓ≤2R. Since 2v>½ log φ, this geometric sum is dominated by its last term. Counting the discarded vertices themselves and the ordered collisions between retained vertices bounds the ball deficit L:

    L(R)/φᴿ ≤ C (κ/φ)^(ξR)
               + Cε n^(−3) exp(R[(4+2ε)v−log φ + 2(2+ε)ξ log α]).

Discarded vertices do not require any pair-count estimate: deleting them from the domain can cost at most their own number in the ball-deficit upper bound.

For c<3/(4μ−log φ) choose c′ slightly larger, then v>μ sufficiently near μ and ε,ξ positive sufficiently small that c′ times the exponent coefficient in brackets is <3. If R is at least a sufficiently small positive multiple of log n, both terms on the right are O(n^(−η)) for some η>0. For smaller R, there is no deficit at all: the trace lower bound for nontrivial hyperbolic congruences, together with ∥K∥₂≤α^(2R+1) and 2R<n, rules them out. Thus the power saving is uniform at all integers R≤c′ log n.

Subtracting consecutive ball counts, then using the positive Fibonacci increment of the integral spheres and the bounded signed-lift correction, proves the asserted strict inequality at every d≤c log n. The exact argument for these last operations is in strict-growing-prefix.md. For n=3U_j this proves strict growth through every radius up to (8c log α)j for any such c, well beyond the scalar local maximum at 8j. The global unimodality theorem includes later radii not covered here.
