# Congruent-number quartic step

The claimed target is `WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2.R2.H2` in the reduction by @hafidh561. Its second hypothesis asks for a point of infinite additive order from the primitive quartic identity. The first hypothesis concerns analytic rank zero and is a separate registered obligation.

For a primitive solution, set \(x=nr/s\) and \(y=n^2w/s^2\). Positivity of \(r,s,r-s\) shows that \(n\) and \(w\) are nonzero. The quartic identity gives the Weierstrass equation, and the tangent law gives \(x(2P)=(r^2+s^2)^2/(4w^2)\). Since \(r-s\) is odd, the numerator is odd and the 2-adic norm is at least four.

For the base curve \(y^2=x^3-n^2x\), prove that once the 2-adic norm of the x-coordinate is at least four, doubling multiplies it by four. The multiples of a finite-order point form a finite set. The growing x-coordinate norms contradict finiteness. Finally transport the point through the supplied change of Weierstrass variables.

The 2-adic criterion is documented in @MoistGavin's public Lean supplement. The proof must compile with the exact registered parent import and stock Mathlib. The final checker must audit the exact registered theorem. [Source](https://gist.github.com/MoistGavin/f276262a77f1ef171fe4a68e980bc669)

The first source checkpoint gives the curve and coordinate norm. The doubling, arithmetic and change-of-variables proofs are in progress.
