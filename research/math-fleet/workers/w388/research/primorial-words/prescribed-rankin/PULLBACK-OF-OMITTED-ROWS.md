# Pulling a prescription onto multiples of a fixed step

Let B be a positive integer. Write A for the seed's available prime labels, D for a nonempty set of prescribed marks in [1,H], and BD for their multiples by B in [1,BH]. Suppose there is one residue a_p at each p∈A, leaving precisely BD uncovered on the seed interval. Then there is an assignment on A without the primes dividing B, leaving precisely D uncovered in [1,H].

Indeed, fix d₀∈D. If p divides B, the seed preserves Bd₀≡0 mod p, so a_p is nonzero and its row hits no multiple of B. For any remaining p, use b_p≡B⁻¹a_p mod p. For every n, the new row hits n if and only if the old row hits Bn. Restricting the seed's exact survivor statement to these multiples therefore proves the assertion. The argument uses no upper bound on the number of prime factors of B and applies to any interval of integers. If D is empty, enlarge [1,H] by its right endpoint H+1, prescribe B(H+1) as the only mark, then crop the last site. This costs one step B at the top of the seed interval.

If the intended marks originally have a spare class at every available p not dividing B, the dilated marks are admissible for the seed. Multiplication by B permutes all residues at the unit primes. At p dividing B all marks occupy only zero. This allows the *intended* smaller sieve to omit p even when D uses every class at p.

## A consequence at the Ford–Green–Konyagin–Maynard–Tao height

Keep an arbitrary fixed finite set E₀ of small withheld primes and put B=∏_{p∈E₀}p. For any other withheld labels use the high-label version in FGKMT-ZERO-PREFIX.md, taking them out from the start. Applying its result to BD then gives exact prescription for every admissible D of size at most (log X)^A on intervals of length

    floor(c_A X log X log₃X / (B log₂X)) − 1.

This explicitly exhibits the cost of the small omitted labels. For fixed E₀ it changes only the constant. For a bounded number of large withheld labels comparable to X and at most (log X)^17 marks, Brunel's original protected-set theorem already gives the required seed, without the parameter change in this PR.

Consequently the four- and six-site cyclic constructions in [research PR #495](https://github.com/tharunekam/math-work/pull/495) can be carried out throughout the stronger height at **every sufficiently large cutoff X**. Their fixed donor is 5 or 7, respectively. Their four or six withheld reserve primes satisfy q_j≍X and q_j>√H. Starting from the undilated prime-pattern configurations with marked diameter ≍X, multiply the actual marks by an integer K≍log X log₃X/log₂X chosen coprime to the donor. Take its constant small enough to fit the full span. The q_j all exceed K, so the donor and reserve incidence patterns and their proved nonincidences persist. Complete this actual marked tuple with small donor and large reserves withheld, using the finite pullback. The auxiliary step B applies only when constructing this completion and does not alter the actual marks or labels after pullback. Restoring their original donor and reserve classes covers the interval, and the cyclic rainbow obstruction prevents the specified reassignment. The marked diameter itself attains this scale.

The cover is a constrained local example. None of these deductions identifies the maximum gap of the full wheel at X. The accompanying Lean statements use explicit Bézout witnesses and the established W388 WheelMultiplier and WheelTranslation modules for the finite pullback. The analytic height uses the published FGKMT sieve and Brunel's protected transfer.
