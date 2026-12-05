# Seven pairwise coprime Fibonacci residuals

For every integer n ≥ 69 one can select seven distinct admissible shifts x = F(s) + F(t)² such that all seven residuals n − x are odd, at least three, and pairwise relatively prime. The lower endpoint is sharp. The analogous sharp endpoints for five and six residuals are 27 and 33, respectively. These statements concern divisibility, irrespective of which residuals are prime.

For n ≥ 588, the seven-residual certificate chooses its shifts from values at most 585. A node contains a family of seven shifts and is reached with some prime residues of n fixed. If two residuals share an odd prime p, then p divides their shift difference and n is congruent to either shift modulo p. The nonzero difference has a finite, directly factorizable list of prime divisors. At each node, the checker enumerates exactly the resulting prime-residue conflicts. For each conflict compatible with the preceding assignments, its subtree verifies another family assuming that congruence. If no such conflict occurs, the current family works. Every edge goes to a strictly earlier node. This gives an exhaustive proof for both parities, with 503 nodes for even inputs and 131 for odd inputs. No primality assumption is made on the residuals.

The independent replay checks 13,314 shift pairs in the two trees, validates every index and parity, and reconstructs the entire set of admissible residuals for the small exceptional inputs. It checks 549 witness families below 588; these include every integer from 69 through 587 inclusive. At n = 68 all possible residuals are 3, 9, 25, 33, 35, 41, 43, 51, 57, 59, 61, 63 and 65. An exhaustive check of every seven-element subset confirms the obstruction at 68.

For five and six residuals, a smaller certificate suffices. Each wheel class chooses a family. Every prime factor of every nonzero within-family shift difference divides the wheel. The verifier checks coprimality against those differences for every class, which guarantees coprimality for all integers in that class. The finite prefixes and last failing cases can be rechecked using the original Fibonacci definition.

These certificates were checked with exact integer arithmetic. The representation conjecture for every n remains open.

    python replay-adaptive.py seven-adaptive.json seven-small.json
    python replay.py min5.json min6.json
    python replay-prefix.py min5.json small5.json
    python replay-prefix.py min6.json small6.json
