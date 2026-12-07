# Arbitrary moving integral cubic images in a physical interval

For every integer cubic P(x)=a x³+b x²+c x+d with a≠0, every ordinary B₃ set A⊂ℤ and every real interval I of diameter R→∞,

    |A∩I∩P(ℤ)| ≤ R^(1/3) (log log R)^(−1/24+o(1)).                          (1)

Every coefficient of P, the input locations and the position of I can change with R. The o(1) is uniform in these choices. This also holds for arbitrary integer-valued rational cubics, by multiplying the polynomial, row, and physical diameter by 6. It follows that a cubic-critical B₃ row needs at least (log log R)^(1/24−o(1)) independently chosen integral cubic images to cover a fixed positive proportion of its sites. The matched polynomial parameter has no relation to the rank of the B₃ site.

## Leading coefficient from a physical subrow

Write m for the displayed count. Select one integer input for each of its distinct matched values and sort these m inputs. Take four of them at ranks 1,1+h,1+2h,1+3h, h=⌊(m−1)/3⌋. Their successive gaps are at least h. In Lagrange interpolation subtract the midpoint of I first, leaving each new ordinate of absolute value ≤R/2 and preserving the cubic coefficient. The absolute denominator at position i=0,1,2,3 is at least i!(3−i)! h³. Summing gives |a|≤2R/(3h³), hence |a|≤43R/m³ for m≥12. This is uniform even when the polynomial changes direction across the chosen values. Integer-valued rational cubics have coefficients in (1/6)ℤ by their Newton basis on four consecutive integers.

## The local image computation

For a prime p>3 not dividing a, translate the variable and apply an invertible affine transformation to the outputs, putting P over Fₚ in the form z³+uz. If u=0 the image has (p+2)/3 elements for p=1 mod 3. If u≠0 the image at every p>3 has exactly (2p+χₚ(−3))/3 elements. To see this, an unequal-input collision fixes x²+xy+y²=−u. The nondegenerate conic has p−χₚ(−3) affine points: completing the square gives the equation U²+3V²=−4u, and the identity Σ_V χₚ(V²−c)=−1 for c≠0 follows from the p−1 factorizations (V−W)(V+W)=c. Let e be the number of diagonal solutions 3x²=−u. It is also the number of value fibers of size two. Each such fiber has a unique double root, and the two critical points, if present, have distinct values since u≠0. If nᵢ counts fibers of size i, the unequal ordered collisions give 2n₂+6n₃=p−χₚ(−3)−e. The identity p=n₁+2n₂+3n₃ and n₂=e therefore give 3(n₁+n₂+n₃)=2p+χₚ(−3).

In particular for every p=1 mod 3 with p∤a, the physical subrow occupies at most (2p+1)/3 residue classes. The local cardinality factor in `HereditaryResidueSieve.md` is at least

    1+(p−1)/(2p+1)² = 1+1/(4p)+O(1/p²).

## Uniform global estimate

Take y=(log R)/10. Discard primes dividing a and use the remaining p≤y, p=1 mod 3. Their product M is ≤R^(1/10+o(1)) by the prime number theorem. The fourth-moment bound gives m³∏Gₚ≤24R+2Mm=O(R); here m=O(R^(1/3)) follows already from distinct triple sums of the physical site set. If m≤R^(1/3)/(log y)^(1/24) there is nothing more to prove. Otherwise the interpolation bound gives |a|≤43(log y)^(1/8). The total reciprocal weight of primes dividing a is at most O(1+log log(2+|a|))=o(log log y), uniformly. Mertens' theorem on p=1 mod 3 now yields log∏Gₚ≥(1/8−o(1))log log y. Taking cube roots proves (1).

For fixed nonzero a and 3ac−b²≠0, use all primes outside the fixed exceptional divisors. The same argument has exponent −1/12 instead of −1/24. An affine image of x³ has a sharper separate local estimate in `CubicResidueLocalCapacity.md`. Earlier branch notes `CubicPolynomialLocalCollisions.md` and `CubicPolynomialMultiplicity.md` supply exact collisions for fixed polynomial enumerations. `CubicPerturbationSieve.md` covers arbitrary real affine images of x³ with a much sharper saving in the input range, via Croot–Mao–Pohoata–Sheffer–Yip, arXiv:2606.17487. Statement (1) concerns an entire general moving integer cubic, its sparse B₃ subimage, and a physical window.

## Kernel and finite computations

`CubicImageLedger.leading_coefficient` proves the displayed sharp bound on four sites directly over ℤ using two successive second divided differences and no division. `CubicImageLedger.image_count` proves the image cardinal from the three finite-field fiber-count premises. Both passed pinned Lean 4.33.1 with warnings fatal. `verify_moving_integral_cubic.py` independently checks every depressed cubic at primes 5 through 257 and 1000 signed-coefficient interpolation tests. The conic parametrization, the choice of four ranked inputs and the analytic prime product in (1) are proved above on paper.
