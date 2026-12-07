# Prime-square translates beyond three trillion

For a prime root m and the interval from m² through (m+1)²−1, consider every integer h = F_i + F_j² with i,j ≥ 2, at least one of F_i and F_j odd, and h ≤ 2m. These are precisely the offsets in the exceptional-square clause H2 of the W47 reduction in upstream PR 220573. A prime representation of m²+h with residual strictly below m² settles that clause for the given input. Counting distinct offsets removes equal sums once and covers every original pair.

The search traverses every prime m between 1,732,051 and 2,000,000. It enumerates every distinct eligible new shift of matching parity in increasing order, retains the first prime residual below m², and stores its two Fibonacci indices. For each root in increasing order, the binary witness file contains two unsigned bytes per eligible offset in increasing order. Indices start from F₀=0 and F₁=1. The choice of the first successful shift tests exactly when the residual can lie in the preceding open square interval. A separate complete verification uses the sieve of Eratosthenes in each preceding interval and exhaustive trial division outside it.

The first 103 roots (through 1,733,500) yield 43,569 exact inputs. In 1,359 of these the search exits the preceding square interval. For example, m=1,732,051 and h=974,313=F₁₂+F₁₆² give n=3,000,001,640,914. The alternative p=2,999,994,959,677, i=19, j=18 represents this n. Lean 4.33.1 verifies a proper factor of every possible odd residual inside that interval and proves irreducibility of m. All 35 distinct odd candidates in the interval are composite. The positive square-plus-two theorem uses only h=2.

The initial program used an upper limit of 12m for the replacement shift. That limit failed at m=1,732,051 and h=2,550,498. The current search allows shifts up to the square of the largest root and checks a strictly positive residual. All reported counts are finite and do not settle the infinite conjecture.

## Complete finite result

All 8,007,072 distinct targets across all 18,587 prime roots in this interval have an eligible odd prime summand below m². Exactly 7,736,644 admit one in the immediately preceding open square interval, while 270,428 have none there. The independent verifier tested all 7,537,632 eligible odd candidates in those negative windows after sieving the entire interval. It also performed exhaustive trial division for 261,708 distinct out-of-window prime summands, counted within each root. The smallest selected prime is 2,999,978,225,521. The compiled verifier exited successfully. The finite result settles every premise instance in the prime-square exceptional clause in this range. The universal n>450 theorem remains open.

To replay, concatenate witnesses/witnesses.xz.part-* in filename order and decompress with xz. The compressed stream SHA-256 is 7d6b70f7d1eb91560ee90980292a57a7238cacecb565832ce86d287ef61f2666. The decompressed witness file SHA-256 is 1ddc0efad1e4658d5036f04884125b78792a20c73b88eb3fe8ee6c2ef7bb1a77. Compile and run the two commands recorded in verification.json. The exhaustive C++ verification covers the full range. The separate Lean kernel proof covers the explicit interval obstruction and the prime root at that input.

## Both neighboring square intervals

Every one of the 8,007,072 input integers has an eligible odd prime summand strictly between (m−2)² and (m+1)². Exactly two lack a summand in the smaller open interval ((m−1)²,(m+1)²). For the other 270,426 inputs missing the preceding interval, an additional prime lies between m² and (m+1)². The supplement gives its two indices; each was independently checked by exhaustive trial division. The two exceptional inputs are 3,080,590,453,796 and 3,462,416,801,546. Their respective largest eligible prime summands are 3,080,585,955,049 and 3,462,410,124,469. Exhaustive factorizations cover all 214 and 224 larger eligible odd candidates.

There is always a prime summand p≥m²−6,488,580. This constant is best possible in the surveyed range. For m=1,860,757 and h=188,497=F₂₄+F₁₄², the largest possible prime is m²−6,488,580. Its witness uses F₈+F₁₈². The complete numerical receipt is neighboring-verification.json.

Lean 4.33.1 has now checked both universal upper bounds with warnings fatal. Each theorem allows arbitrary Fibonacci indices. The two proofs rule out every larger eligible odd prime using proper factors. Their module-by-module source hashes, compiler command lines, output, and zero exit statuses appear in universal-prime-upper-native.json.

## Prime-free neighborhoods of prime squares

For every integer radius B and threshold L there is a prime m>L such that the closed interval [m²−B,m²+B] contains no prime. Choose a prime a>B+2. Set Q equal to the product of a²−d and a²+d for all 1≤d≤B. Every factor is coprime to a. Dirichlet's theorem provides arbitrarily large primes m congruent to a modulo Q. Each m²±d then has the proper divisor a²±d, and m divides the center. This rules out any absolute window, including 6,488,580, as a universal witness bound.

It follows that for any Fibonacci index limits S,T, any block length H, and any threshold L, one can choose a single prime m>L such that every prime representation of each m²+h for 0≤h≤H has s>S or t>T. Apply the prime-free interval with radius F_S+F_T²+H. The argument also covers representations without the original parity restriction. PrimeSquareGap.lean and PrimeSquareIndexEscape.lean have been checked in Lean 4.33.1 with only the stock axioms reported in their native receipts. They take the standard Dirichlet theorem as an explicit premise. PrimeSquareDirichlet.lean connects this premise to Mathlib's Nat.forall_exists_prime_gt_and_modEq. The unbounded representation problem remains open.

## Shared prime witnesses

Across all 18,587 roots, 1,010,891 prime witnesses counted by root cover all 8,007,072 distinct inputs. Every root uses at most 99 primes. Independent Lucas certification replayed 2,588,578 nodes across 37 batches and checked the exact coverage of each shift. At the first root, 1,732,051, 42 primes suffice for 423 distinct offsets. The native Lean kernel checked all 33 index rows and their arbitrary-index coverage theorem with the primality predicate supplied as input. See coordinate-menu-verification.json and pilot-menu-native.json for the numerical and formal scopes.

An earlier worker theorem in UnboundedPrimeSquareIndices.lean excludes bounded Fibonacci indices at the single offset h=2 in a prescribed reduced progression. The two-sided obstruction above extends to all 0≤h≤H simultaneously. PrimeSquareResidue.lean gives a single reduced subprogression inside each prescribed reduced progression in which the whole square neighborhood is prime-free for every sufficiently large root. Its native kernel receipt is prime-square-residue-native.json.
