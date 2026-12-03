# The last nonpowerful record in OEIS A379773

**Theorem.** Among positive integers setting a strict record in the divisor-pair statistic of OEIS A379772, the largest integer with a prime factor of exponent one is
$$
B=293388480000=2^9\,3^5\,5^4\,7^3\,11.
$$
It is the 68th positive record. Every positive record from the 69th onward is powerful.

Michael De Vlieger's OEIS entry conjectures that these records are powerful starting at index 68 and provides a table through index 171. Its value at 68 already gives the one-index correction. Canonical pull request 113447 by xor2k had already formalized that counterexample, the closed divisor-count formula, the minimum representative for fixed exponents, and the finite prefix through B. The registered definition admits zero as an initial record, so this endpoint has index 69 there. The theorem proved here concerns **all** positive records strictly above B. The author also asks about cubefull examples at large indices. The published positive term 71 already has this property. [OEIS A379773](https://oeis.org/A379773), [author’s table](https://oeis.org/A379773/b379773.txt), [OEIS A379772](https://oeis.org/A379772), [prior formal disproof](https://github.com/lefttosolve2/open-math-agents/pull/113447)

## The exponent statistic

A positive integer is admissible if it has at least two distinct prime factors and is divisible by a cube greater than one. Write its prime factorization as a list of positive exponents E. The score counts unordered factorizations whose two prime supports are strictly nested, whose gcd is nontrivial, and for which neither factor divides the other. Strict inclusion is the Type B condition in the author's illustration. Orient the pair by placing the factor with smaller support first, and let its exponent for a prime of exponent e be i. The choices are 0≤i<e with at least one zero. Subtract the choices in which 2i≤e at every prime, still requiring a zero. In each of the remaining choices some i>e/2, so the common divisor is nontrivial. The strict inclusion makes divisibility in the opposite direction impossible. Thus the score is
$$
F(E)=A-B_1-C+D,\qquad A=\prod e,\quad B_1=\prod(e-1),\quad C=\prod(\lfloor e/2\rfloor+1),\quad D=\prod\lfloor e/2\rfloor.
$$
The formula agrees with the preceding formal disproof. [Author’s Type B classification](https://oeis.org/A376687)

Let p_i be the i-th prime, starting with 2. Since F depends only on the exponent multiset, a strict record has its exponents in weakly decreasing order on the consecutive primes starting at 2. Missing primes or inversions would give a smaller positive admissible integer with the same score. Attaching one exponent 1 changes the score on E to G(E)=A−C. Further exponents 1 leave it unchanged, so a nonpowerful record must have the form
$$
N=p_{r+1}\prod_{i=1}^{r}p_i^{e_i},\qquad e_1\ge\cdots\ge e_r\ge2,\quad e_1\ge3.
$$
There are infinitely many positive records. Indeed the score of 2^a·3 for a≥3 is a−⌊a/2⌋−1, which is unbounded.

## A bound on each exponent

For fixed r and i let l_i be the least positive integer with p_i^{l_i}>p_{r+1}p_{r+2}. A necessary condition for a positive nonpowerful record is
$$
e_i\le u_i=2l_i+1.
$$
Suppose e=e_i≥2l_i+2. Remove l_i copies of p_i, raise the exponent of p_{r+1} to 2, and adjoin p_{r+2} to exponent 1. The resulting number is strictly smaller, admissible, and still has exactly one exponent 1. Its score minus G(E) equals
$$
(e-2l_i)A_{-i}-\bigl(2\lfloor(e-l_i)/2\rfloor-\lfloor e/2\rfloor+1\bigr)C_{-i},
$$
where a subscript −i omits that index. Write d=e−2l_i≥2. The coefficient of C_{−i} is at most ⌈d/2⌉+1≤d. Also A_{−i}≥C_{−i} since all exponents are at least two. Thus the score does not decrease, contradicting the record condition.

## Exclusion of every r≥17

Remove the singleton and increment e_j at some j≤r. The factor p_j/p_{r+1} reduces the integer. For r≥2 the new integer is admissible. With δ=e_j mod 2, the new score minus the old is
$$
A_{-j}-e_j B_{1,-j}-\delta C_{-j}+(\lfloor e_j/2\rfloor+\delta)D_{-j}.
$$
Take j=r. If e_r=2 the C term disappears. If e_r≥3, then C_{-r}/A_{-r}≤(3/4)^{r−1}, since (⌊e/2⌋+1)/e≤3/4 for e≥3. Since e_i≤u_i, a sufficient condition for a strict improvement is
$$
u_r\prod_{i<r}(1-1/u_i)+(3/4)^{r-1}<1. \tag{1}
$$
For r=17,…,32, direct rational evaluation at the first r+2 primes gives a maximum below 0.908, attained at 17. File `tail-certificates.json` records the exact fractions.

For r≥33 put P=p_{r−14}≥67. Then p_{r+1}p_{r+2}<P³. For P>2³¹, Bertrand's postulate gives the two successor bounds 2¹⁵P and 2¹⁶P. Equality P=2³¹ is excluded because P is prime. In the remaining range use the following blocks. For each block the indicated U is its upper endpoint, there are at least sixteen listed primes in (U,V], and V²<L³. Thus p_{r+2}≤V if P lies in that block. The accompanying verifier checks each prime by trial division.

| L | U | V |
|---:|---:|---:|
| 64 | 256 | 349 |
| 256 | 2048 | 2153 |
| 2048 | 65536 | 65651 |
| 65536 | 8388608 | 8388841 |
| 8388608 | 2147483648 | 2147483999 |

Consequently the last fifteen caps are at most seven. The expression in (1) is then at most
$$
7(6/7)^{14}+(3/4)^{14}=\frac{21499137256385946159}{26008445689991790592}<1.
$$
This excludes every r≥17.

## Finite certificate for 1≤r≤16

The exponent caps give 82,338,172 sorted vectors with e₁≥3. A table of 51 explicit lists in `finite-witnesses.json` suffices. Each list W specifies the admissible integer M(W)=∏p_i^{W_i} with computable score F(W). The following exhaustive test has no failed case.

1. Form the sorted vector E and N=p_{r+1}M(E).
2. If r≥2, discard E whenever some increment e_j↦e_j+1 gives F(E+1_j)≥G(E). The modified vector uses no singleton, so its integer is smaller.
3. Discard N≤B. For every remaining vector some table entry W has M(W)<N and F(W)≥G(E).

The independent direct traversal classified 82,044,949 vectors by step 2, 357 by the size bound, and the remaining 292,866 by the witness table. The supplied C++ program uses exact integers, its own divisor-choice counting for the table scores, and opposite recursion order from the discovery search. Rank one has no admissible increment, so it uses the size bound.

The second verifier `finite_verify.py` checks the same coverage by recursively assigning exponents from smallest to largest. In each box, the smallest possible remaining entries give a lower bound for N, and the caps give an upper bound. G increases weakly in each exponent: increasing e by one adds A_{−i}−δC_{−i}≥0. Therefore the score at the upper endpoint bounds every score in the box. The verifier discards a whole box if its largest N≤B, or if a single table witness lies below its smallest N and reaches its largest score.

It can also certify an entire box by the last-exponent increment. To certify A_{−r}≥e_r B_{1,−r}+δ C_{−r}, it bounds each unassigned ratio (e−1)/e by its value at the cap, and each unassigned (⌊e/2⌋+1)/e by the maximum over its integer interval. At a remaining individual vector it checks all increments directly. This independent procedure visited 127,458 boxes, including internal nodes, and found no exception. The witness table contains explicit integers via prime factorizations. Its use requires only checking these inequalities; the heuristic used to discover the 51 entries is unnecessary.

Finally the smaller prefix can be enumerated by sorted exponents with M(E)≤B. Equal scores after the first singleton allow omission of further singletons. This gives 68 positive records up to B. The penultimate record 161363664000 has score 444; B has score 450 and exponent one at 11. These values agree both with the author's table and the earlier disproof. The infinite and finite exclusions above finish the theorem.

## Cubefull examples

The same canonical enumeration through 10³⁴ gives 502 positive records, of which 293 are cubefull. The first cubefull one is the 14th, 108000. The first after index 68 is 591666768000=2⁷3⁴5³7³11³ at index 71, already in the author’s table. At the later index 502 the integer 9307479415710386738957607878400000 has exponent vector (11,8,5,5,4,3,3,3,3). These are verified examples. The argument for eventual powerfulness proves no eventual cubefull assertion.

## Evidence and provenance

The finite certificates establish a computer-assisted integer proof. A Lean kernel verification of the corrected all-records theorem is a separate deliverable. The earlier pull request reports kernel verification of its literal counterexample and prefix. The original author supplies the sequence and conjecture. This mathematical investigation, proof write-up and search software were developed with AI assistance.

Primary references: [original sequence and its data](https://oeis.org/A379773), [underlying factor-pair statistic](https://oeis.org/A379772), [prior finite formal disproof](https://github.com/lefttosolve2/open-math-agents/pull/113447), [immutable file on the prior contributor’s branch](https://github.com/lefttosolve2/open-math-agents/blob/6ff3c495df1585d5683b918829c3a394b5e7ce78/proofs/oeis-a379773.lean).
