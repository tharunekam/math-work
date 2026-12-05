# Second-exponent obstructions for Erdős 1052

Let q = 970157363036161. Suppose n is unitary perfect, q divides n, and only 53 and q may occur as repeated odd prime divisors. Write v_q(n) = 2^j t with t odd. An earlier result forces these hypotheses, with even v_q(n), on the two-repeated-prime branch where v₂(v₅₃(n)) = 23.

The 79 certificates in this directory give 19 unconditional dyadic exclusions and 60 exclusions conditional on a divisor of t. The 19 new values of j are 17, 19, 21, 22, 25, 28, 30, 35, 36, 37, 39, 41, 44, 45, 47, 52, 63, 75 and 78. They are disjoint from the thirteen values in `Unitary53SecondExponent.secondary_levels`.

| j | Forbidden divisors of t | Fraction of odd t excluded |
|---:|---|---:|
| 7 | 3, 7, 13, 23, 31, 37, 43, 47, 53, 55, 59, 71, 107, 121 | 58.2787% |
| 10 | 3, 17, 25, 29, 37, 53, 55, 67, 71, 95, 107, 113, 115, 121 | 48.9762% |
| 11 | 5, 21, 27, 29, 37, 39, 43, 47, 53, 59, 61, 69, 83, 89, 93, 97, 99, 101, 109, 113, 121 | 44.1376% |
| 18 | 5, 9, 11, 13, 29, 51, 57, 61, 67, 71, 109 | 46.9430% |

A row (j,d) gives a prime p dividing q^(2^j d)+1. If d divides t, the quotient t/d is odd, so p divides q^(v_q(n))+1. The unitary-perfect identity now forces p to divide n. Every prime along the displayed paths lies outside {2,53,q}. It occurs with exponent one in n and contributes its successor to the unitary divisor sum. Either one successor is divisible by r², or two distinct successors are divisible by r. In either case the unitary divisor sum 2n contains r² for an odd prime r outside the two exceptions.

For (7,7), the modular witness is 490215937. Its successor is divisible by 1291, whose successor is divisible by 17. Since 9 divides 18, this forces 3². For (7,3), 307969 and its forced successor divisor 103 each supply 13. At j = 17 the seed is 10691018753, whose successor is divisible by 13² for every odd t.

On the level-23 branch, the earlier bound gives f = v_q(n) divisible by 128. Combining both sets of exclusions leaves at most 25.8157% of the positive integers u = f/128. Equivalently, fewer than 1 in 495 positive integer exponents f survives. These figures count admissible residue classes of exponents. They do not estimate the frequency of unitary-perfect numbers. For k ≥ 7 the class v₂(f)=k has weight 1/2^(k−6) in u. Within it the odd multiplier is equidistributed modulo the least common multiple of the odd divisors. The tail k > 78 is included in full. The exact period, count and reduced fractions appear in `density.json`.

## Reproduction and scope

Run `python build.py` with SymPy to select the compact certificates from the discovery outputs. Run `python verify.py` with the standard library to check each modular residue, prime, path edge, terminal multiplicity and exact level density. It proves primality by trial division below 30000 and recursively checks 108 complete Lucas certificates above that threshold. `python density.py` independently checks the densities by inclusion-exclusion on coprime blocks and combines them into a complete period of u. `python generate_lean.py` regenerates the five table modules next to this directory. The sixth module supplies the common successor-path lemmas. The research manifest records all six source hashes and their named targets for the pinned Lean checker.

The bounded searches in the JSONL files record their individual limits. The targeted search in `target.cpp` found two additional modular witnesses at (7,7). The 79 positive certificates alone establish the exclusions. Factoring (q^128+1)/2 and the uniform upper bound required by the registered parent remain open here. The research manifest and a successful native replay do not constitute an upstream Lean acceptance.
