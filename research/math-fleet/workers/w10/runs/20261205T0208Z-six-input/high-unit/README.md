# Large third coefficients with two prescribed marks

For first slope 1, every second slope from 2 to 64, and every pair of marks 1 ≤ r ≤ 4, r < s ≤ 128, enumerate all c with 10^9 < c ≤ 10^30. The two generalized Pell equations and convergence proof in the sibling inverse packet determine these c exactly. The lower endpoint makes this search disjoint from the unit-slope interval of the current generation.

For any further mark x write x+1=dq² with d squarefree. Every prime p dividing d has odd exponent in x+1. Squarehood forces p to divide either bx+1 or cx+1, since otherwise the product has odd exponent at p. As x≡−1 modulo p, this gives p dividing (b−1)(c−1). Thus d divides that product. Through x ≤ 10^6 it suffices to enumerate its squarefree divisors formed from primes at most 10^6+1. A product tree in blocks finds these primes via exact gcd without factoring the entire coefficient. The code compares d(bx+1)(cx+1) to a square and restores q in its output ordinate. The square and parity tests are exact. An independent small-box program uses direct integer multiplication for both stages.

For c ≤ 10^18 the exact Pell projection uses the sibling signature/prerequisites code, dividing each support into its two smaller known factors before factoring. Search bounds for the remaining c are those in the small-input census. All stored ordinates satisfy the original cubic. The projection can resume from its checked output.

```sh
python3 pairs.py 64 128 4 1000000001 1000000000000000000000000000000 pairs.jsonl
python3 extend.py pairs.jsonl marks.jsonl 1000000
python3 project_bounded.py marks.jsonl pell.jsonl
python3 audit.py > summary.json
```
