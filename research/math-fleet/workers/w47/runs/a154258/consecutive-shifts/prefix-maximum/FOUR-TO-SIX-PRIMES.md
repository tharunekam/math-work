# Sharp Sun input windows for four, five and six fixed odd primes

For each budget r in {4,5,6}, the table gives the largest H such that all H consecutive inputs can be represented using primes drawn from one set of r odd primes. Linear and squared Fibonacci indices are at least two, and at least one of the two Fibonacci values is odd. No assumption on the magnitude of the starting input enters the upper bounds.

| r | Odd starting input | Even starting input | Primes attaining both bounds | Concrete intervals |
|---:|---:|---:|---|---|
| 4 | 55 | 54 | 5, 11, 17, 31 | 7–61 and 8–61 |
| 5 | 86 | 85 | 7, 13, 19, 53, 59 | 9–94 and 10–94 |
| 6 | 106 | 105 | 7, 11, 23, 29, 43, 73 | 9–114 and 10–114 |

For example, every choice of six odd primes misses at least one input in every block of 107. This constrains a choice of prime summands across a window. The universal existence of some prime summand at each individual input is a separate open assertion.

## Exact finite reduction for parity-preserving translates

Write S for the eligible shifts, R for the 394 values attained with 2≤s≤32, 2≤t≤16. Let a be any integer and 1≤H≤190. The mask of j in [0,H) with a+j in S is contained in the mask of some translate of R of the same anchor parity. Conversely every rectangle mask is realized as a subset of the true mask for its own anchor.

Apply the complete cluster compression from PROOF.md to the points in [a,a+H). Preserve the parity of the translation in its three nontrivial cases. If the points lie on one common ordinary Fibonacci value, move that value to F_2=1 or F_3=2 according to parity. Original square-index eligibility is then preserved. For an unbounded square row, move its square to F_4²=9 if odd, or F_6²=64 if even. All retained top-row ordinary indices are at most 14. Both possible bare square points are in the rectangle: 9=F_6+F_2² and 64=F_10+F_4². A singleton can be moved to the rectangle member 2 or 3 of the same parity. The bounded mixed-index case uses no translation. Empty masks affect no upper bound. The argument includes negative anchors; the input prime can exceed the beginning of the window.

For an odd prime p used near input n, its anchor a=n−p has the parity opposite n. A collection of r primes covering [n,n+H) therefore gives r same-parity rectangle masks whose union covers all H positions. This argument imposes fewer constraints on the masks than actual primality, so a failed finite cover test is an unconditional upper bound for primes.

## Search and verification

Enumerate every nonempty anchor through a=x−j, x in R, 0≤j<H. Group equal masks, keep the inclusion-maximal ones, and search the remaining finite covering problem exactly. Choose any uncovered bit j and try each available mask containing j. Removing the bits it covers and reducing the budget by one enumerates every possible cover. The sum of the greatest k available individual gains is a valid upper bound on how many missing bits k masks can cover. Caching failed states and deleting subset masks preserves existence. The independent Python and JavaScript implementations choose their search branches differently.

For each budget and starting parity, the positive length is witnessed by the listed actual primes and by an explicit (n,p,s,t) table in fixed-prime-witnesses.json. Failure at the immediately following length proves global optimality because any longer cover restricts to its initial segment. The finite check files record the exact masks and search counts. The earlier bounds for one, two and three primes were 6,17,46 for unrestricted starting parity. This reduction also reproves the two- and three-prime bounds without a long automaton run.
