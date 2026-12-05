# Cubic bases with the largest possible gap between the two Bₕ thresholds

Use H(λ) for the least positive coefficient mass of a nonzero **balanced** integer polynomial vanishing at λ, and K(λ) for the least total coefficient mass of any nonzero integer polynomial vanishing at λ. The two bounded-perturbation results of `BoundedPowerPerturbations.md` give universal success exactly below H and existence of an eventually Bₕ perturbation exactly below K. Always

    H(λ) ≤ K(λ) ≤ 2 H(λ).

For the second inequality the balanced polynomial attaining H has total mass 2H. The following family attains that upper bound with unbounded H, even at algebraic degree three.

For any prime p let λ be the positive root of

    G(X)=X³−p(X²+X+1).

Then H(λ)=p+1 and K(λ)=2(p+1). In particular some bounded integer perturbation of λⁿ is eventually B_(2p+1), while another bounded perturbation already fails B_(p+1) on every tail. Every bounded perturbation fails B_(2p+2) on every tail.

## Exact coefficient bounds

The polynomial is Eisenstein at p. It is monic, irreducible over the rationals and has a positive root in (p,p+1), as follows from evaluating G at p and p+1. The equation 1=p(λ⁻¹+λ⁻²+λ⁻³) determines the positive root uniquely since the right side is strictly decreasing.

Multiply by X−1 to obtain

    (X−1)G(X)=X⁴−(p+1)X³+p.

This gives H≤p+1 and K≤2p+2. In any balanced root relation with at most p terms of either sign, cancel common exponents and take the greatest exponent n. Its λⁿ term is opposed by at most p terms of exponent ≤n−1, totaling at most pλ^(n−1)<λⁿ. This proves H≥p+1.

Suppose a nonzero root polynomial F has total coefficient mass ≤2p+1. Remove any initial power of X and write n for its degree, c₀ for its nonzero constant coefficient, and c_n for its leading coefficient. Since G is monic and irreducible, n≥3 and G divides F in ℤ[X]: monic long division over the integers leaves a remainder of degree below 3, which must vanish because it has λ as a root. Therefore |c₀|≥p. The arithmetic mass left for the coefficients strictly between the constant and leading terms is at most

    2p+1 − |c_n| − |c₀| ≤ p.

Since λ>1 and |c_n|≥1,

    λⁿ ≤ p λ^(n−1)+|c₀| ≤ p λ^(n−1)+2p.

But the defining equation gives (λ−p)λ²=p(λ+1)>2p. As n≥3, this contradicts the previous inequality. Hence K≥2p+2.

## A concrete integer perturbation with low-order collisions

For C=1 the low-order failure has an explicit source. The polynomial has no negative real root, since at −x with x>0 its value is −x³−p(x²−x+1)<0. Its two other roots are nonreal conjugates z and z̄, with |z|²=p/λ<1 by the product of the three roots. The power sum b_n=λⁿ+zⁿ+z̄ⁿ is an integer, by the integer-coefficient recurrence and its first three integral power sums. Moreover b_n−λⁿ→0. The balanced polynomial above yields

    b_(n+4) + p b_n = (p+1)b_(n+3),

which gives distinct multisets on every increasing tail. In contrast the bounded periodic marking in `BoundedPowerPerturbations.md` provides the high-order example, with the same leading scale C=1.

For instance p=2 gives the cubic root of X³−2X²−2X−2, for which H=3, K=6: one bounded integer perturbation is eventually B₅, another fails B₃ on every tail, and none is eventually B₆.
