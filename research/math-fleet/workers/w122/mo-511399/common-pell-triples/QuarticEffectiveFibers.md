# All heights on 37 quartic fibers and all four-mark coefficient replacements through parameter 45

For \(B=t^2+2,\ C=B^4-4B^3+5B^2-3B+1\), the four positive inputs
\[
 B-1,\quad (t^2-t+1)^2-1,\quad (t^2+t+1)^2-1,\quad (t^3+t)^2-2
\]
are the **complete set at every height** on 37 of the first 44 fibers \(2\le t\le45\). The list includes every parameter \(2\le t\le24\). The seven remaining parameters are \(25,35,39,42,43,44,45\). For them the earlier search up to \(10^{350}\) found the four displayed inputs. The present proof also determines, for all 44 parameters, every choice of a positive replacement coefficient that keeps all four displayed inputs when the other two coefficients are fixed. In each of the 132 choices, the original coefficient is the only one.

These finite-fiber results complement the [classification of recurrent rational formulas](QuarticAllRecurrentInputs.md). The latter theorem alone does not bound the inputs of a fixed curve.

## Complete individual fibers

The [generalized Pell verifier](../sadowski-special-fibers/verify_generic_norm_cover.mjs) enumerates the possible squarefree parts of the three factors from the prime divisors of the coefficient differences. For \(1+a_i x=d_i y_i^2\), each pair gives a generalized Pell equation with norm \((a_i-a_j)^2\). Split pair fields give divisor enumeration. Otherwise one uses two orbit sequences and rigorous interval logarithms, or one orbit sequence with an effective index bound and modular exclusions. The underlying [two-field proof](../projective-grids/CompleteThreeFibers.md), [permutation of the coefficient order](../projective-grids/NineUnrestrictedFibers.md), and [single-field proof](../projective-grids/SingleOrbitExponentBound.md) give the all-height implications. The present cases use the existing arithmetic and verification routines directly.

The 37 fiber certificates cover 268 surviving square-class triples. Their two-field calculations check 10,527 orbit pairs. The 149 single-field calculations check 1,097 orbits and 3,982,321 exponent-residue tests. For example, \((1,6,595)\) has exactly the positive inputs \(5,8,48,98\), and \((1,11,9890)\) has exactly \(10,48,168,898\). On each of the other seven fibers the available period search leaves at least one unresolved class. The certificates list the positive square root for every reported input.

## Retaining prescribed marks

Fix two coefficients and a source third coefficient \(c_0\). At each displayed mark \(x_i\), a positive integer \(c\) replaces \(c_0\) exactly when \(1+cx_i=d_i y_i^2\), with \(d_i=\operatorname{sf}(1+c_0x_i)\). This follows by cancelling the fixed two factors in the square-class group. For any three prescribed marks these are precisely the same three-factor square-class equations with \(c\) unknown. The [previous replacement argument](../projective-grids/FourMarkRigidity.md) gives the completeness justification.

Among the 528 three-mark prescriptions tested, the recorded computation closes 340 at all coefficient heights. For every closed prescription its sole positive coefficient is \(c_0\). The two-field replays cover 90 prescriptions and 2,178 orbit pairs. The single-field replays cover 250 prescriptions, 1,084 orbits and 21,773,756 exponent-residue tests. For every parameter and every choice of the coefficient being replaced, at least one of its four possible three-mark prescriptions was closed. Any replacement retaining all four must satisfy that closed prescription. This proves all 132 four-mark claims despite the unresolved three-mark prescriptions.

The [replay](verify-quartic-effective-fibers.mjs) checks the [full certificates](quartic-effective-fibers.json) and verifies that each of the 132 four-mark cases has a closed three-mark projection.

~~~sh
node verify-quartic-effective-fibers.mjs
~~~
