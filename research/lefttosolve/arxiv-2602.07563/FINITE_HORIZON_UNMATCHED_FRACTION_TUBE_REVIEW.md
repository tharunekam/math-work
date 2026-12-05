# Independent verification of the unmatched-fraction variance bound

The independent review used the actual finite-horizon queue and the same notation as FINITE_HORIZON_UNMATCHED_FRACTION_TUBE.md. The gap potential has gradient bounded below by \(b=m\rho\) in each coordinate by the deterministic gap slopes. Its Radon–Nikodym density relative to product rate-\(b\) exponentials is therefore coordinatewise decreasing. Product association supplies the required upper bound on every increasing moment envelope. The Hessian in logarithmic gaps dominates \(b\operatorname{diag}(E_i)\); the Brascamp–Lieb estimate applies after smooth convex approximation.

The conditional label variance costs at most \(4k/\rho^2\). An alternate gap-moment computation uses Hölder with exponents \(3,3/2\) and the triangle inequality in \(L^3\). Under the product law,
\[
 \{\mathbb E[E_i(1+x\bar A_i)^2]\}^{1/2}
 \le 6^{1/6} b^{-1/2}\bigl(1+6^{1/3}x\bar h_i/\rho\bigr).
\]
The manuscript instead uses Cauchy–Schwarz and the fourth moment, giving its stated \(\sqrt2(1+24^{1/4}\sqrt5\,x/\rho)^2\) bound. Both estimates, with the preceding conditional variance, fit \(6k(1+5x/\rho)^2/\rho^2\). At the closed endpoints of the claimed tube the centered cosine expectation is at least \(1/4\).

The argument applies to every permitted shorter dimension, including a single surplus column. It establishes a partial region of the original complex moment transform by ordinary mathematics. The unchanged full unit-disk question requires further work.
