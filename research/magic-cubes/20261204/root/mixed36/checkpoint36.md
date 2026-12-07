# W14 checkpoint 36 — four required split primes and three genus-four curves

The registered theorem asks for nine distinct positive integer cubes in a 3×3 semi-magic square. The root is open. The restrictions below concern a six-root strip in the equivalent additive grid. They are research results and carry no upstream root submission.

## All heights on twenty primitive strips

For lower roots i<k<m write D=k³−i³ and E=m³−i³. A rational third column in reduced common denominator q has positive integer numerators x<y<z with y³−x³=Dq³ and z³−x³=Eq³. Put h=y−x, k′=z−x, T=x+y+z. Then

    h k′ (k′−h) T = q³(Eh−Dk′).

At every denominator prime the three numerators are units with equal cubes. When a pair coincides modulo p≠3, its positive difference contains p^{3v_p(q)}. When all three are distinct, their sum contains that power. At 3 all three differences have valuation at least 3v₃(q)−1. If the outer pair is never the sole coincident pair, q³ divides h(k′−h)T. Thus k′/gcd(h,k′) divides E. Permuting gives the two analogous divisor constraints. The separate case where a coincidence occurs at every prime forces M=h k′(k′−h)/q³ to be a positive integer less than E/4. Its possible slopes have square discriminant 3M(4DE(E−D)−M³).

Both finite tests were exhausted for all twenty primitive strips with six distinct roots at most 500. Each test returned only the two old columns. A new column therefore needs four distinct primes of q congruent to 1 modulo 3. One prime must realize each exclusive pair collision XY, XZ, YZ, and one must have all three residues distinct. This conclusion has no height or denominator cutoff.

## Fully mixed denominators

The subsequent exact search ruled out every reduced q≤10,000,000 for those twenty strips and every q≤100,000,000 for the smallest strip (2,15),(9,16),(33,34). For that strip D=721 and E=35929. Independent implementations counted 348,207 candidate denominators and 1,950,439 candidate differences. Only q=3,323,341, x=333,054,146 and y=333,133,653 survived the positive-pair test. The required third cube lies strictly between 336,970,857³ and 336,970,858³. A scaled copy of this particular strip in a full integral grid would have maximum cube root greater than 3,400,000,000.

Across the full 3,399-strip atlas a separate search examined 444,643,584 presentations of reduced root-difference slopes with denominator at most 512, recovering all 410 expected old columns in the box and zero new columns. Its regenerated atlas matches checkpoint 35 byte for byte, SHA-256 e4c7de47271cc95dce403b4a8d4bfa7cbbc778a8c9eac88150cb353eb4a35745.

## Global descent on the smallest strip

A simultaneous descent of y−ωx, z−ωx, z−ωy over the Eisenstein integers reduced the possibilities to three explicit triples of cubic classes. A second implementation reproduced all six local filters at 81,16,49,13,19,31. Writing F=E−D, the rational Vandermonde level M has cube class M₀ equal to 5208, 342, or DEF/27=33779870936. With M=M₀/v³, the square discriminant yields

    W² + 3 = (12DEF / M₀³) v⁹.

On the three genus-four curves the positive reduced parameters with numerator and denominator at most 30,000 were exhausted independently. Only v=1 occurs on each of the first two models, giving W=±7491/868 and ±29815/57 respectively. The third model has no point in the box. The first two parameters recover precisely the original columns. Larger parameters remain open.

The conditional denominator inequalities were independently kernel-checked in Lean 4.33.1, with proofs of B³≤27E and A⁶≤27DB³ under the stated divisibility hypotheses. The warning-free source has SHA-256 91f1ebe750b3e1b0e5923f7abb62a8fc4c667b3c6ddd8ba856cb17a428689a4a. Both results depend on propext and Quot.sound. These auxiliary declarations are distinct from the catalog target.

MO485909 was reconciled separately. Left to Solve credited @tharunekam on 2026-12-06, proof receipt 13884, original upstream landing 06f74194e709bd3407bebcecba983a00e0e6c779. Independent statement review remains pending.
