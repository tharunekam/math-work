# Extending a periodic certificate by arbitrary finite data

For every finite list of positive coefficients there is a single positive seventh power coprime to 6 which makes each listed linear value composite, every term with ℓ = k+1 modulo 4 composite, and every point k=ℓ+1 composite. This includes both adjacent diagonals and any prescribed finite exponent box. The quantifier over finite lists precedes the existential multiplier; it does not provide one multiplier for the entire plane.

The proof carries a modulus A, a base x, and previously available divisors. For a new coefficient c set d=c·x^D+1, replace x by x+A·d, and enlarge A to A·d. Congruence preserves every previous divisor and makes d divide the new value. Positivity gives 1<d≤(x+A·d)^D. Induction implements this for any strictly positive D. For D=7 a concrete starting base 9957769799197 has seventh power congruent to 165952680463 modulo 16926659444730.

The pinned native Lean build accepted the complete file with exit 0, including `finite_extension` and `arbitrary_finite_plus_periodic`. This is worker research for the open root.
