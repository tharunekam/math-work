# Opposite products in a compressed Bose–Chowla set

Let q be any odd prime power, m a monic irreducible cubic over F_q, and θ a root. Let U be any subset of F_q and let M=(q³−1)/2. Fix a generator of F_{q³}^× and take the discrete logarithms of θ−u, reduced modulo M. If the resulting set is B₃ in the cyclic group of order M, then, uniformly in m and U,

    2|U|³ ≤ q³ + 13 (3 sqrt(q)+16) q².
    |U| ≤ M^(1/3) + O(sqrt(q)).

This rules out an asymptotic coefficient greater than one from arbitrary modular B₃ thinnings of the quotient by {1,−1} of a degree-three Bose–Chowla family. It leaves open the interval problem, including interval representatives that have nontrivial collisions modulo M. The six-label incidence estimate below also quantifies how many collisions survive arbitrary deletions. The lower Bose–Chowla construction itself is classical.

## A uniform two-coordinate estimate

Let T consist of ordered sextuples (x₁,x₂,x₃,y₁,y₂,y₃) such that the monic products f(X)=∏(X−xᵢ) and g(X)=∏(X−yᵢ) satisfy f+g=2m. Repeats within either triple are allowed. The two sides cannot share a root, since m never vanishes on F_q. Evaluating at θ identifies this condition with f(θ)=−g(θ). Conversely, the vanishing of the monic cubic (f+g)/2 at θ forces the polynomial identity.

For any two distinct coordinate positions, prescribe that their values lie in arbitrary I,J⊆F_q. The count differs from q|I||J| by at most

    E=(3 sqrt(q)+16)q².

Write χ for the quadratic character with χ(0)=0. We use the usual Weil inequality for a polynomial of degree k that is not a scalar times a square: its complete quadratic-character sum has absolute value at most (k−1)sqrt(q).

For two same-side coordinates r,s let P=(X−r)(X−s). Vary the remaining root z, so g=2m−P(X)(X−z). The total number of distinct F_q-roots of these q cubics, counted separately for each z, is q−|{r,s}|: every y distinct from the poles determines exactly one z, and the poles give no roots. For any monic cubic G over an odd finite field, the number of ordered full splittings equals 2n(G)+χ(disc G)−1, where n(G) counts distinct rational roots. This follows from checking the three separable factorization types (Frobenius parity is the discriminant character) and the double and triple root types. Finite fields are perfect. The formula therefore includes collisions among labels.

The discriminant polynomial Δ(z) of g has degree at most four. Write its coefficients in descending powers as A,B,C,D,E₀; each is of degree at most four in s for fixed r because the cubic coefficients are affine in each of s and z and the discriminant has total degree at most four. If Δ is a scalar times a quadratic square, then B³−4ABC+8A²D=0 by coefficient comparison, also valid at A=0. At s=r, put Y=X−r. The cubic g becomes Y³+(z+constant)Y²+linear·Y+2m(r). Its discriminant has cubic coefficient −8m(r) and vanishing quartic coefficient. Thus this test polynomial in s is nonzero at r and has degree at most twelve. For each r there are at most twelve exceptional s. Off the exception set the completed pair count therefore differs from q by at most 3 sqrt(q)+4. For every pair, including exceptional ones, the count is at most 2q: fixing y₁ away from the poles forces z and leaves at most two orders of y₂,y₃. Thus each exceptional pair contributes error at most q. Summing gives the asserted E.

For opposite-side coordinates x₁=r, y₁=s, the case r=s gives no solution. Otherwise write

    f=(X−r)((X−s)²+b(X−s)+c),  c=2m(s)/(s−r),
    g=(X−s)((X−r)²+b'(X−r)+d), d=2m(r)/(r−s).

The coefficient of X² gives b'=K−b, K=2[X²]m+3(r+s). For every b these choices have f+g=2m: the cubic and quadratic coefficients match and the remainder of degree at most one vanishes at r,s. The ordered splitting count summed over b is

    Σ_b (1+χ(b²−4c))(1+χ((K−b)²−4d)).

Each single quadratic character sum is −1, since the constant inside the square test is nonzero (equivalently, factor the difference of two squares). The product is a nonsquare unless the two squarefree monic quadratics coincide. Coincidence requires c=d, hence m(s)+m(r)=0. There are at most three such s per r in every odd characteristic. Away from these exceptions the pair count differs from q by at most 3 sqrt(q)+2. The exceptional count is at most 4q for each pair and equal coordinates have count zero. The total error is again bounded by E. All remaining coordinate choices follow from permuting the roots and swapping the cubics.

## The deletion inequality

Put h=q−|U|. In each sextuple let t count the positions outside U, including multiplicities. For t=0,…,6 one has

    1−t+t(t−1)/5 ≤ 1_{t=0}+1_{t=6}.

This polynomial equals one at the endpoints, zero at one and five, and is negative at two, three and four. The two-coordinate estimate with unrestricted I or J gives total |T|=q³+O(E), each one-position incidence q²h+O(E), and each pair incidence qh²+O(E), with absolute implied constant one. Upon summing the displayed polynomial the combined error is at most (1+6+6)E. All six deleted can occur in at most 2h³ ordered sextuples: fix x₁,x₂,y₁ outside U. They force x₃ by evaluation at y₁ unless the equations are inconsistent, then leave at most two ordered choices for y₂,y₃. Thus the number of solutions all of whose labels survive is at least

    q³−6q²h+6qh²−2h³−13E = 2|U|³−q³−13E.

Each surviving solution violates modular B₃. Distinct base-field labels project injectively because θ−u=−(θ−v) would imply 2θ∈F_q. Opposite products differ before quotienting and never come from equal multisets. Thus a modular B₃ thinning has no such solution. Taking cube roots of the resulting finite inequality gives the asserted asymptotic, using M=(q³−1)/2 and adding O(sqrt(q)) to (q³/2)^(1/3).

The argument uses one standard complete character-sum theorem. It does not assume distribution of the chosen U and does not require proving equidistribution of triples of prescribed labels. Finite algebra and the sieve are intended as independent checker targets; the present note itself is a written proof.

Reference for the character-sum inequality: L. Babai et al., Theorem 3.7, https://people.cs.uchicago.edu/~laci/papers/span1.pdf (Weil's multiplicative character-sum estimate). For the underlying construction see R. C. Bose and S. Chowla, Theorems in the additive theory of numbers, Comment. Math. Helv. 37 (1962/63), 141–147.
