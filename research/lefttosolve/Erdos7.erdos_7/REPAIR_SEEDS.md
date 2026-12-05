# Necessary hole counts for an Erdős 7 repair seed

Let $M>1$ be odd. For each divisor $d>1$ of $M$, choose one residue class modulo $d$. Write $H$ for the number of residues modulo $M$ missed by the union, and $\tau(M)$ for its divisor count. Then $H\ge\tau(M)$ in either of the following cases.

- $M$ has at most four distinct prime factors, with arbitrary exponents.
- $M$ has at most nine distinct prime factors, and its smallest prime factor has exponent one.

Both cases exclude $M$ from the seed hypothesis H1 of the registered reduction. The reduction requires that the missed residues lie in a list of length $h$, hence $H\le h$, and that $(p-2)h<\tau(M)-1$ for a fresh prime $p\ge3$. Since $p-2\ge1$, this implies $H<\tau(M)-1$. For $M=1$, the divisor budget itself is zero.

## Counting actual residues

Write $M=\prod_{i=1}^k q_i^{e_i}$ with its distinct primes in increasing order and let $p_i$ be the $i$-th odd prime. The Chinese remainder theorem identifies *individual* residues modulo $M$ with tuples of $e_i$ base-$q_i$ digits. At each slot choose an injective copy of $p_i$ digit values, possible because $p_i\le q_i$. At level $a$ of coordinate $i$, remove the prescribed $a$-th digit of the class modulo $q_i^a$ if it belongs to the selected alphabet. If it is absent, remove any one selected value. The remaining $d_i=p_i-1$ choices per slot give a box of exactly

$$
B=\prod_{i=1}^k d_i^{e_i}
$$

distinct residues of the **actual** modulus $M$. Every pure prime-power class misses the box. Exactly $k$ indices enter $B$.

A surviving class whose prime-exponent vector is $f$ fixes that many digits at each prime. Its fraction in the box is $\prod_i d_i^{-f_i}$. Empty classes can be replaced by arbitrary cylinders of that pattern for an upper estimate on coverage. All subsequent calculations use precisely these $k$ coordinates. In particular $H\ge(1-U_k)B$, where $U_k$ is the corresponding mixed-class coverage upper bound.

## Computing the covered fraction

The program first groups all unit-exponent pairs involving index one. Each requires one of the two digits of the first ranked prime. On a fixed one of these digits the conditions on the leaves use independent coordinates. Minimizing the missed count over all partitions of the leaves gives the group bound. For each remaining squarefree semiprime, in increasing denominator order, add its weight times the probability of missing the earlier pairs disjoint from its support. For ties, use increasing modulus.

To upper-bound this miss probability, align all distinguished digits at each free coordinate. With the other digits fixed, alignment can only decrease the covered values in this coordinate. For the resulting graph of disjoint pairs, the selected vertices that match distinguished digits must be an independent set. The program sums over all subsets of the free vertices, multiplying by $d_j-1$ for each nonselected coordinate.

For the remaining supports use the full graph of earlier pairs. Its aligned miss probability depends only on the prime support of the new cylinder. The sum over allowed positive exponents at one index is $1/(d_i-1)$ for arbitrary exponents, or $1/d_i$ when capped at one. Multiply these sums over the support. For a support of size two, subtract the weight of its unit-exponent semiprime, already counted above. These geometric sums bound the finite tails at every possible $M$ in the applicable family. This is the same counting inequality as in PERIOD_GEOMETRIC.md. The stand-alone script evaluates it by rank-specific subset sums, independently of the graph-deletion implementation in period_crosscheck.py.

## Comparing the box with the divisor budget

For $d\ge2$ the sequence $d^e/(e+1)$ is nondecreasing for $e\ge1$, because $d(e+1)\ge e+2$. Thus $B/\tau(M)\ge\prod_{i=1}^k d_i/2^k=:b_k$. The table gives exact rational results.

| $k$ | Permitted exponents | $U_k$ | $b_k$ | Lower bound for $H/\tau(M)$ |
|---:|---|---:|---:|---:|
| 1 | All | $0$ | 1 | $1$ |
| 2 | All | $1/3$ | 2 | $4/3$ |
| 3 | All | $2/3$ | 6 | $2$ |
| 4 | All | $2293/2592$ | 30 | $1495/432$ |
| 5 | Smallest exponent one | $486877/777600$ | 180 | $290723/4320$ |
| 6 | Smallest exponent one | $1486740473/2052864000$ | 1440 | $566123527/1425600$ |
| 7 | Smallest exponent one | $42643008731/52348032000$ | 12960 | $9705023269/4039200$ |
| 8 | Smallest exponent one | $86156302509379/96739163136000$ | 142560 | $10582860626621/678585600$ |
| 9 | Smallest exponent one | $497015743244033/522391480934400$ | 1995840 | $25375737690367/261740160$ |

Every last-column entry is at least one, which gives $H\ge\tau(M)>\tau(M)-1$. In the exponent-one case the restriction concerns the *smallest prime factor*, irrespective of the values of the other exponents.

## Source and verification

The upstream base commit is 36d66cd0e5a7eb060e859763f07dc4a046d1c18c. The definitions of H1 and H2 and their implication to the root are in the reduction file, Git blob 4d2957834945985a4175bf3ace3d2dd17224604b. The H2 proof file is Git blob d981d79c346e84dfca0b8f389bb8b3f1f100fa85. [Reduction source](https://github.com/lefttosolve2/open-math-agents/blob/36d66cd0e5a7eb060e859763f07dc4a046d1c18c/reductions/Erdos7.erdos_7.R1.lean) · [H2 proof source](https://github.com/lefttosolve2/open-math-agents/blob/36d66cd0e5a7eb060e859763f07dc4a046d1c18c/proofs/Erdos7.erdos_7.R1.H2.lean)

Run **python3 repair_seed_bounds.py** to reproduce every table entry using integer counts and exact rational arithmetic. These results prove restrictions on H1 by a mathematical argument with an exact finite computation. They do not decide H1 for all odd periods or settle the root theorem.

