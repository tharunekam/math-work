# Power grids on the complete 1,680 stripe

Let `m` and `A` be the multiplier and modulus of the 607-divisor certificate in `stripe-1680-hierarchical.json`. Its separate exact replay establishes that every natural multiplier in the progression `m + A t` makes all terms with vertical exponent divisible by 1,680 composite. This file describes a strengthening for a subfamily of those multipliers.

Let `E = 187008222937536000` be the least common multiple of 2 and the 607 listed generator exponents. Each divisor modulus `p` satisfies `m = -g^(-c) mod p`, so `m^E = 1 mod p`. Also `m = 1 mod 6`. Pairwise coprimality gives `m^E = 1 mod A` directly. The included checker independently evaluates that last modular power.

For **every** odd integer `d > 1` coprime to `E`, put `v = d⁻¹ mod E` and take the least residue `r = m^v mod A`. For **every** integer `x > 1` with `x = r mod A`, its power `x^d` is congruent to `m mod A`. It is therefore in the original progression: since `m` is its representative in `[0,A)`, no further lower bound on `x^d` is necessary. In particular `x^d` is coprime to 6. This gives simultaneously for each such multiplier:

* every exponent pair with the vertical exponent a multiple of 1,680;
* every exponent pair in `d N × d N`. Indeed the term is `1 + (x 2^u 3^v)^d`, divisible by `1 + x 2^u 3^v`. This divisor is strictly between 1 and the term.

The identity `m^E = 1 mod A` also gives that `r` is coprime to `A`. Dirichlet’s theorem therefore allows infinitely many prime choices for the base `x` in this progression.

For a finite set of admissible odd degrees, apply the statement with their product and use its exponents one degree at a time. The multiplier and the common progression can depend on this finite set. No uniform selection for infinitely many degrees is asserted.

For `d = 29` the inverse is `77382712939670069`. The JSON gives the exact decimal root, multiplier, and modulus. A local prime obstruction for each of the eight smaller odd prime degrees makes 29 the least possible odd prime degree for the fixed, untranslated CRT residue. A separate choice of phases or of the multiplier residue is outside this minimality assertion.

Run `python3 stripe_1680_power29.py` next to the hierarchical certificate. The executable checks all 607 generator equations, both modular-power identities, the least-residue formulas, and each claimed smaller-degree obstruction. These power-grid calculations are an independent arithmetic companion to the stripe's Lean proof.
