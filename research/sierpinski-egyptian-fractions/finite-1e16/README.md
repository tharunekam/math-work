# Sierpiński Egyptian fractions through 10¹⁶

For every natural number $n$ with $2 \le n \le 10^{16}$, there exist positive integers $x,y,z$ such that $5/n=1/x+1/y+1/z$. The theorem `SierpinskiRangeSixteen` proves this in Lean against the project's registered Sierpiński root reduction R2. The preceding accepted finite proof in this project establishes the bound $10^{15}$.

The proof reduces a general denominator to a prime divisor, solves primes outside the progression $p=278460k+1$ using the registered theorem, and applies the 25 necessary congruence conditions from the same reduction. There are 35,911,800,618 indices in the finite interval. The checked bit sieve leaves 13,824. The new balanced Lean certificate tree handles one unit, 10,491 proper factors, and 3,332 positive type I decompositions.

The optional JavaScript verifier takes a different route after the original masks. It verifies coefficients on 298 coupled classes and removes four further affine classes. Among the resulting 1,236 indices it checks one unit, 922 proper factors, and 313 explicit positive integer triples using integer arithmetic. Run `node finite-cover-1e16.mjs` in this directory.

## Lean verification

The pinned formal-conjectures revision is `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. It uses Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The prerequisite is `reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.lean` in `lefttosolve2/open-math-agents` at `f174bf3fe32504980d836f7fc08fc0063673a3af`. Its Git blob is `2150a04f5e8de94335121fa6b1e97b2f2e2515d3`.

To reproduce the check, stage that reduction as `OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2` in the pinned formal-conjectures checkout and build it with Lake. From that checkout, run `lake env lean` on a copy of `RangeSixteen.lean` with `#print axioms SierpinskiRangeSixteen` appended. The complete native setup, including the Lake library stanza, is in the archived [workflow](https://github.com/tharunekam/math-work/blob/8b0d313e24a5c90e1358cc91453eeb6de2288d03/.github/workflows/w9061627-finite-1e16.yml).

The original source passed with exit status zero. Lean reported `[propext, Classical.choice, Quot.sound]`. The first run emitted 584 proof-declaration style messages, two unused simp-argument messages and one module-docstring message. Its complete diagnostic output and receipt are preserved alongside the proof. [Native verification](https://github.com/tharunekam/math-work/actions/runs/48050675432) · [Original artifact](https://github.com/tharunekam/math-work/actions/runs/48050675432/artifacts/16166915810)

The bit-sieve soundness argument and prefix enumeration adapt the project's accepted finite proof at Git blob `1c112edc1f5d3a5e5fbb61d2c9ce14f8a6f30292`. The wider bit rows, position index, certificate tree and all range-specific identities in this source were generated for $10^{16}$.
