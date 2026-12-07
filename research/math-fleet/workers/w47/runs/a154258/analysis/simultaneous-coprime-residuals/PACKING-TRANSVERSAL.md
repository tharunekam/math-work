# Exact packing and hitting numbers for genuine Fibonacci residuals

For an integer input $n$, take all distinct positive odd residuals $n-F_s-F_t^2$ of size at least 3 with $s,t\ge2$, where at least one of $F_s,F_t$ is odd. A packing is a pairwise-coprime subfamily. A hit is divisibility by any prescribed integer greater than 1. Taking a prime factor of each divisor in a hitting family gives a prime hitting family of at most the same size.

## Seven residuals

The stock Lean theorem `seven_coprime_iff` gives the exact inputs with a seven-element packing. They are 33–35, 39–41, 43–59, 61–67, and every input at least 69. For every input at least 69 all seven shifts may be chosen at most 1211. The simultaneous theorem `cover_packing_7` proves pointwise that a seven-packing exists if and only if every six prescribed nontrivial divisors miss one admissible residual. The negative direction uses explicit six-divisor covers at every excluded input. The final `CoreExact7` certificate is a single stock theorem with a source SHA-256 of `771fea8e19e1e80dcfb5257b37a6d359563219e4960cc471640ed2bbd202c409` and checked interface SHA-256 `4deddcaddf6faf54c71519821712cdea0fc94d2ac9ae80e94c206ba03b15eca3`. The archived transitive build includes every underlying compiler command, input hash, local dependency hash, and stdout.

## The first strict inequality

At input 443 the maximum size of a packing is 14 and the minimum size of a hitting family is 15. Stock Lean proves both upper and lower bounds for the unrestricted indices in `Gap443.packing_transversal_gap`. All 30 possible positive odd residuals are checked. Since $F_{15}=610$ and $F_9^2=1156$, the completeness argument only has to enumerate $2\le s<15$ and $2\le t<9$.

The ten prime residuals are 41, 269, 271, 353, 379, 397, 421, 431, 433, and 439. They require ten separate divisors in any hitting family. The residuals 201, 415, and 413 are pairwise coprime and coprime to all ten primes. They are also each coprime to each of 209, 253, and 437. The latter three numbers factor as $11\cdot19$, $11\cdot23$, and $19\cdot23$, with greatest common divisor 1 across all three. They require at least two further divisors. These disjoint obligations prove the lower bound $10+3+2=15$. The ten primes together with 3, 5, 7, 11, and 19 hit all 30 residuals, attaining the bound.

For the packing upper bound, first classify residuals divisible by one of the ten listed primes or by 3, 5, or 7, selecting one such prime as their class. Those remaining are divisible by two members of the set ${11,19,23}$, so any two share a factor. This gives 14 classes, each containing at most one member of any packing. A packing attaining 14 consists of 41, 57, 65, 253, 269, 271, 329, 353, 379, 397, 421, 431, 433, and 439.

At every input from 0 through 442 the packing and hitting numbers agree. `first-packing-transversal-gap.json` records an explicit packing and an equal-cardinality prime cover for every one of those inputs. Its independent integer verifier reconstructs every eligible shift from the Fibonacci recurrence, checks membership and every pairwise gcd of each packing, and checks coverage of every residual. This minimal-input calculation has its own verification record separate from the stock theorem for 443.

The methods certify divisor avoidance and pairwise coprimality. The claimed A154258 prime-representation theorem remains open.
