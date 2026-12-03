# Independent review of the sharpness examples

The ordinary proof in MOMENT_SHARPNESS.md passes independent review at SHA-256 bd98412e467f4c8922d9299bd65f42d0de08848c6cd845b911737f8c9a39cae6.

I checked the reductions for the 34 residual roots and the two root-orbit constructions. For degrees 17 and 19 the joined product equals one; removing one root makes its reciprocal the predicted phase. The first nonreal augmented power sum is of degree 17. For degrees 16 and 18 the two minus signs in the products cancel. Adding the distinct real root minus one makes that root the predicted singleton and leaves the first nonreal residual sum at degree 16. In both examples the two orbits are disjoint and contain no reciprocal pair because the orders prevent a common root and the exponents differ by two. The imaginary part at the first failed moment is nonzero since the chosen tenth root of unity is nonreal.

At the fixed chord the phase map has one circle for each allowed phase, and distinct circles meet only at the chord endpoints. Each step of the inductive construction therefore has finitely many forbidden positions on an otherwise available circle. This establishes actual 37-point general position. Neither construction claims the no-rainbow property needed in the catalog core.

I reran the exact rational-angle certificate in isolated Python and reproduced sharpness-results.json byte for byte, SHA-256 a583d11cd4128ea1b4d1e4872110bdf0a8b0de7966718119b61543a7b2678909. These are ordinary mathematical and finite arithmetic checks.
