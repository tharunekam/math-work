# Complete elimination of the countably infinite digit languages

Of the 186 H2 increment slopes with denominator at most 100 which passed the finite-ray screen, 146 admit uncountably many infinite digit words and 40 have countably many. Each of the 40 countable languages fails the rational-square input endpoint condition for every word. Combined with the previous screens, this rules out 2,897 of 3,043 reduced increment ratios in the range 0<dj/di<1 with denominator at most 100. The 146 remaining slopes require further analysis. Ratios at least 1 fail the maximum 33/70.

## Classifying the repeating words

Prune dead ends from the reachable graph as in SQUARE_ENDPOINTS.md. Compute its strongly connected components by two depth-first passes. A component with a vertex having two distinct internal outgoing transitions admits uncountably many rays: at that vertex choose either outgoing digit, then follow a path back to the vertex, and repeat. Return paths may be chosen to stop at the first return. Thus independent binary choices give distinct infinite digit sequences.

If no such component exists, every cyclic component is a simple cycle. The condensation graph is acyclic. While traveling to a final periodic orbit, a word may traverse any simple cycle a finite number of extra times before taking one of finitely many exits. The maximum number of free exponents is the largest number of cyclic components on a path from an initial digit, minus one for the terminal cycle. Among the 40 countable languages, 38 have at most one free exponent; exactly two (dj/di equal to 11/58 or 50/99) have at most two. All paths with no variable exponent are included in the tests below. Crossing a simple-cycle entry permits termination on its periodic orbit as well as each choice of exit after a possibly empty number of complete repeats. Following these alternatives recursively enumerates all word templates, including fixed connecting words.

For one free loop, a template with the decimal point after a fixed initial prefix has value

    x(k) = A+B·10^(−Lk)

with A>0 and fixed rational B, and L the loop length. For two free loops the value is

    x(k,h) = A+B·10^(−Lk)+C·10^(−Lk−Mh).

The coefficients follow by summing each repeated digit block geometrically. Independent direct evaluation at several exponent assignments agrees exactly with these expressions. For each template we must rule out both 2x and 20x being a rational square.

The one-loop case also has a qualitative integral-point argument. A genuine repeat-before-exit gives B≠0: choosing different numbers of loops before using a different outgoing digit makes infinitely many different infinite words, while a real number has at most two decimal representations. For k=6t+r and λ∈{2,20}, the square assumption λx(k)=y² gives (10^(3Lt)y)²=λA(10^(2Lt))³+λB10^(−Lr). The coefficients are fixed nonzero rationals. The rational square on the left has uniformly bounded denominator, so scaling by a constant gives integral points on a fixed nonsingular Mordell curve. Siegel's theorem yields finiteness per r, but the following congruence calculation excludes every exponent.

## Finite exclusions for all exponents

For each λ and each template, multiply x by λd² for d the common denominator of its rational coefficients. The multiplier d² preserves the rational square test. The resulting coefficients are integers. At any odd prime p other than 5 the powers of ten are units. Choose an exponent modulus m such that (10ᴸ)ᵐ≡1 modulo p for every block length in the template. Divide all coefficients by their greatest common power of p. If its exponent is odd, a potentially square value requires that the reduced expression vanish modulo p; if the exponent is even, its residue must be zero or a quadratic residue. These are necessary conditions even if the eventual real number is rational rather than integral, since its denominator after clearing coefficients is a power of ten.

At a fixed p each condition depends only on k modulo m, or on (k,h) modulo m. Intersect the necessary residue sets across primes. Once the intersection is empty every tuple of nonnegative exponents is excluded. For all one-loop tests m=2520 sufficed, while m=60 sufficed for all two-loop tests. The two one-loop implementations use respectively a polynomial multiplied by 10^(2Lk) and the original reciprocal-power expression, which differ by a unit square at each prime. The two-loop replay uses pointwise Euler's criterion independently of the vectorized residue masks.

Across the 38 one-loop slopes there are 81 fixed and 56 distinct one-variable templates. For 11/58 the respective counts of fixed, one-variable and two-variable templates are 8, 9 and 4. For 50/99 they are 5, 5 and 4. Thus the combined computations exclude 94 fixed templates, 70 one-variable templates and 8 two-variable templates, each at both scales. No finite-exponent cutoff is used. All 40 increment slopes are excluded for every registered H2 block width and repeat count.

Reproduction:
- `python cycle_structure.py 100` classifies the strongly connected components.
- `python loop_sieve.py 100` certifies the one-loop slopes.
- `python two_loop_sieve.py` certifies both two-loop slopes and their single-loop and fixed alternatives.
- `python verify_loop_sieve.py` independently replays the congruences pointwise and checks independently encoded one-loop parameterizations.

The two-variable vectorized implementation uses NumPy; the pointwise replay uses SymPy for the list of primes. The rational-slope and graph proof texts distinguish this particular H2 obstruction from the full infinitude conjecture.
