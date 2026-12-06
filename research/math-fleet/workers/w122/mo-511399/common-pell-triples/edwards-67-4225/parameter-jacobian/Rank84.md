# Rank at least 84 on the six-index parameter Jacobian

Fix the six Edwards indices 8, 10, 13, 17, 26 and 65. Put rᵢ = 1/kᵢ². Their simultaneous parameter curve C is the smooth projective normalization of the equations (1−rᵢ)uᵢ² = d−rᵢ. Its genus is 49 and the rational rank of its Jacobian is at least 84. The usual strict rank bound in classical Chabauty therefore fails on this parameter curve. Determining all its rational parameters remains open.

## Character factors

The simple zero at each distinct rᵢ proves independence of the six square classes over Q(d). The map to the parameter line has degree 64. The six finite zeros and infinity each have inertia of order two over the algebraic closure. Riemann–Hurwitz gives 2g−2 = −128 + 7·32 = 96.

For each subset S consider the quotient v² = ∏ᵢ∈S (1−rᵢ)(d−rᵢ). A subset of size three or four gives a genus-one curve. A subset of size five or six gives a genus-two curve. Pullback embeds the holomorphic differentials of each quotient into the corresponding sign-character eigenspace on C. Distinct subsets have distinct characters. The dimensions sum to 35 + 2·7 = 49. The induced homomorphism from the product of the 42 quotient Jacobians to J(C) is an isogeny over Q, as its differential is an isomorphism in characteristic zero.

## Two independent classes on every factor

Both d=1 and d=67/4225 lift rationally to C. On each quotient take one point over each value and subtract a rational branch point. For an odd-degree model the branch point used is infinity. For an even-degree model invert d−r₁ to move the first branch point to infinity. Independent choices of the signs of the two ordinates preserve independence. The verifier reconstructs all models and the two rational divisors from the indices.

On each factor a good prime with group order prime to 5 excludes rational 5-torsion. At further good primes p with 5 dividing N = #J(Fₚ), multiply both reduced classes by N/5 and determine the kernel of the map from F₅² that they define. The recorded kernels intersect trivially on every factor. Any integral relation between the two rational classes must then have both coefficients divisible by five. Absence of rational 5-torsion allows division of the relation, which excludes every nonzero integral relation. Hence each of the 42 factors has rank at least two.

The independent replay counts points on elliptic factors directly. On genus-two factors it counts both the base field and its quadratic extension, uses #J(Fₚ) = (N₁²+N₂)/2 − p, and performs exact Cantor addition on reduced Mumford divisors. All auxiliary witness primes are at most 139.

Run `python verify.py` with SymPy installed. The resulting JSON gives the group orders and surviving coefficient pairs for each reduction.
