# Forced 8191 from ordinary prime data

`Force8191PortableFinal.forced` proves `8191 ∣ n` in Lean 4.33.1. Its inputs use natural numbers and a duplicate-free list `P` of ordinary primes. The exponent parameters `a` and `e` stand for the binary exponent and the exponent of 41, respectively.

| Input | Mathematical statement |
| --- | --- |
| Ordinary factors and core | Each listed value is a prime different from 2 and divides `n`. The list contains 3, 5, 7, 13, 127, 163, 1303, 3301 and 3361. Every listed prime at most 5641 belongs to this core. |
| Ordinary product balance | `(2^a+1)(1+41^e) ∏(p+1) = 2^(a+1) 41^e ∏p`. Both products run over `P`. |
| Closure | Every prime divisor `q` of a listed successor `p+1` belongs to `P` whenever `q ≠ 2` and `q ≠ 41`. |
| Unique supplier | A listed `q` dividing two listed successors forces the corresponding two primes to be equal. |
| Binary seed exclusion | A listed divisor of `2^a+1` divides no listed successor. |
| Squarefreeness | For any two listed entries `p` and `q`, `q²` does not divide `p+1`. |
| Registered exponent hypotheses | `a ≡ 2 mod 4`, `64 ≤ a`, and `1048576 ∣ e`. |

`Force8191ListBalance.split` proves exact product identities for both the denominator and numerator after separating the nine core entries. `exponent_pos` proves `e>0` directly from the balance and positivity of the denominator product. The generic edge bound follows from the parity of the two prime entries.

For an outside leaf, closure restricts the prime support of its successor to 2, 41 and the fixed core. The proof certifies the witnesses that block 3, 7, 13, 127 and 163 by unique supply. It blocks 5 by proving `5 ∣ 2^a+1` from `a ≡ 2 mod 4`. The terminal-powers theorem handles the remaining three primes using squarefreeness. The forest reciprocal estimate and Euler-product strict inequality then produce the contradiction under `8191 ∤ n`.

The proof begins after extracting the ordinary-prime balance and supplier laws. The canonical registered target also requires this extraction from the unitary-perfect assumptions. The kernel replay uses the eight named forest, seed, budget and Euler modules and `Force8191TerminalPowers`. The recorded replay uses a split of the seed computation into eight submodules and its common definitions. Each imported source and object is identified in the receipt. The replay script expects those checked dependencies on the specified search paths.
