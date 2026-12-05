# Coprime Gaussian norm fibers

For positive coprime `a,b`, a Gaussian integer `w` of norm `ab` divides the scalar `ab`, since `w * star w` is its norm. Split that divisor of a product into `u|a` and `v|b` with `uv=w`, using the decomposition-monoid instance on the Euclidean domain of Gaussian integers. The natural norms divide `a²` and `b²`, respectively, and multiply to `ab`. The kernel-checked arithmetic lemma forces them to be `a` and `b`.

For two such representations of the same `w`, the first factors divide `a` and the second factors divide `b`. Coprimality of those scalar coefficients forces either first factor to divide the other. They differ by a Gaussian unit, and cancellation determines the second factor. Choosing one pair for each `w` identifies its entire fiber with the four Gaussian units. Zero norms are separate because cancellation uses the first factor being nonzero: if a coefficient is zero then coprimality makes the other one, and its fiber consists of the four units.

The registered solution is the resulting equivalence over multiplication, including the required pointwise product equality. The full theorem is in progress.
