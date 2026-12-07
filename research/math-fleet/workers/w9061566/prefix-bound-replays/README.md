# Prefix collision cutoffs for the finite Erdős–Turán step

Let T be a finite set of nonnegative integers such that T + T contains every integer from 0 through 328. Then T has at least 28 elements. The 26-point exclusion uses 92,668 bitset extension calls. A separate native residue calculation excludes 27. Both conclusions hold without an upper bound on the representation counts. In the registered 26–34 band the surviving cardinalities are 28–34.

## Two counting budgets

A set of k points supplies k(k+1)/2 unordered pairs, including diagonals. Therefore a set of at most 25 points cannot cover 329 distinct sums. For k = 26, pick one pair for each of the 329 targets. Exactly 22 unordered pairs remain. If T contains e even and o odd members, its odd sums have exactly eo unordered witnesses. The target includes 164 odd integers. Thus the budget of spare odd pairs is at most eo − 164 ≤ 169 − 164 = 5.

For a prefix P = T ∩ [0,b], let D(P) be the number of unordered pairs minus the number of distinct sums, and define Dₒ(P) using only the odd sums. Both functions are nondecreasing under inclusion. A sum with m witnesses contributes max(0,m−1) to its corresponding count. Consequently every prefix satisfies D(P) ≤ 22 and Dₒ(P) ≤ 5.

## The local obstruction

Visit the integers in increasing order. When inserting a, the new unordered pairs have sums a+p for earlier choices p, along with 2a. These sums are all distinct. The diagonal 2a exceeds every earlier sum. Each previous occurrence of a+p increases D by one and increases Dₒ by one if a+p is odd. A position a may be skipped only if a is already represented, since later choices exceed it. Equivalently, the next chosen integer is at most the least missing sum.

Two separate implementations in `check_prefix.py` check these conditions. One stores the chosen set and its sumset in integer bitsets, reads the collision counts from their cardinalities, and branches on the next point. The other stores the sum multiplicities in an array, increments its two counters directly, and considers each position individually. At horizon 60 both have three terminal branches/selections. At horizon 61 both have zero. The first examines 92,668 candidates and admits 16,651 prefixes to expansion. The second examines 168,684 calls. Neither uses a representation cap. This proves that 26 points cannot cover through 328.

## Residue-class refinement

For each modulus m = 2, 3, 4, 5, enumerate all possible occupancy vectors (c₀,…,cₘ₋₁) of sum k. The total number of unordered pairs with sum in residue r is the sum of the products cᵢcⱼ over i < j with i+j ≡ r, plus the sum of cᵢ(cᵢ+1)/2 over 2i ≡ r. Subtract the number of obligatory targets in that residue, floor((328−r)/m)+1, to obtain its budget. A negative budget rules out the occupancy vector.

An insertion wastes one unordered pair in its residue whenever the sum previously occurred or exceeds the target. For each modulus, at least one of the final occupancy vectors must dominate the observed waste vector in every coordinate. Different moduli may retain unrelated vectors. This permits extra branches and preserves completeness of the exclusion.

The source `residue_check.cpp` tests the total budget and the four residue conditions after each insertion. Its optional ordered cap counts a strict pair twice and a diagonal once. Since the new unordered pairs at any insertion have distinct sums, these increments detect every cap violation. For k = 27 with cap seven, the run through horizon 120 checked 214,641,213 insertions, admitted 31,638,407 prefixes and found zero survivors. The greatest first missing sum was 97. Every hypothetical 27-point set satisfying the registered conditions would have a prefix in this exhausted search. With the cap guard disabled, a second exact run through 120 checked 821,438,285 candidates, admitted 112,094,997 prefixes, and found zero survivors. The maximum first missing sum was 106. This proves the 28-point lower bound for arbitrary two-additive bases of the interval.

For each modulus m the table encodes the first m−1 budget coordinates in base 1+k(k+1)/2−329. All feasible budgets are nonnegative and sum to the total budget, hence fit the base. Taking suffix maxima of the last budget along the other coordinate axes implements the exact dominance test.

## Reproduction

```sh
python3 check_prefix.py
c++ -std=c++17 -O3 -Wall -Wextra -Werror residue_check.cpp -o residue_check
./residue_check 27 97 1
./residue_check 27 106 0
```

The deterministic run results are in `validation26.json` and `validation27.json`. The Lean sources formalize the selector recurrence, prove exhaustiveness, and relate the stored coefficients to ordinary additive representations. The kernel receipt identifies the declarations actually checked.

The cutoff applies to [the canonical four-band reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos28.erdos_28.R1.H1.R3.H1.R1.lean). Borwein, Choi and Chu reported maximum length 41 and maximum degree 328 in their larger cap-seven basis enumeration. See Table 1 of [An old conjecture of Erdős–Turán on additive bases](https://www.sfu.ca/~schoia/paper/erdos.pdf). The short-prefix certificates here establish their stated cutoffs directly.

Running `python3 check_profiles.py ./residue_check` independently recomputes the surviving final occupancy vectors by straightforward enumeration and recomputes each prefix sum multiset from scratch. It matches the native search at two complete small horizons, including the numbers of visited, admitted and surviving branches. The positive-control results are in `validation-residue-controls.json`.

For the compositional kernel check, use `python3 verify_lean.py --lean /path/to/lean` with Lean 4.33.1. It generates the split files, checks each one with warnings as errors, records each source hash, and reports the axioms for the closed numerical calculation and the quantified ordinary-coverage theorem. The generators determine only how to split the calculation. Lean reduces each remaining subtree and checks every joining step.

## Two auxiliary counts

Coverage through 164 initially forces at least 19 points in [0,164], since there are 82 distinct odd targets and 18 points yield at most 81 odd unordered pairs. In fact 19 points leave at most 25 total and eight odd duplicate pairs. Applying the same two independent Python recurrences through 68 also excludes 19. The bitset search checks 846,506 candidates and the position search 1,552,025. The data are recorded in `validation19.json`. Thus the lower-half count at 164 in every registered band can be raised from 18 to at least 20.

Coverage through 657 also forces at least 37 points in [0,657] by the same parity argument. There are 329 odd targets, and 36 points have at most 324 odd unordered pairs.

The same residue budgets improve the bound at 657 once more. With 37 points there are 703 unordered pairs and 658 obligatory targets. The native calculation with no cap, through horizon 110, examined 71,285,918 insertions and admitted 10,316,995 prefixes. The maximum first missing sum was 99 and there were zero survivors. Thus coverage through 657 requires at least 38 points. The full residue solver accepts an optional fourth numeric parameter for the target, for example `./residue_check 37 99 0 657`.
