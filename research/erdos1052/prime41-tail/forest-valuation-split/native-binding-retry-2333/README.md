# From the ordinary balance to the ten-prime lower bound

Let $F$ satisfy the factorization interface in `Repeated41FactorizationCover`. Let $P$ be a duplicate-free list of its ordinary primes, all different from 2 and 41 and containing all ten primes of `core10`. Suppose the natural-number balance holds,

$$
(2^a+1)(1+41^e)\prod_{p\in P}(p+1)=2^{a+1}41^e\prod_{p\in P}p,
$$

and suppose $a\equiv2\pmod4$. **Then $a\ge3642$. Under the registered condition $3\nmid a$, one obtains $a\ge3646$.** The same argument retains the binary descendant forest with 41-adic weight at least 674 from `cover_cutoff`.

## Factorization supplies primality and divisibility

If $p$ is an $F$-prime, the list $[p]$ is a permutation of its factor list by uniqueness. Zero cannot be prime, since $[0]$ and $[0,2]$ would be prime lists of equal product and unequal lengths. One cannot be prime, since $[1]$ and the empty list would have the same problem. Thus every $F$-prime is at least two.

Suppose $x\mid n$ and $n>0$. In a decomposition $n=xk$, both factors are positive. Concatenating their prime lists gives a list of product $n$, hence a permutation of the factor list for $n$. In particular, any prime divisor $p$ occurs in the factor list of $n$ by applying this to $x=p$. Conversely, every element of the list divides its product. Thus every prime other than 2 is odd, since an even prime has 2 in its singleton prime factorization.

## Deriving the forest hypotheses

The child list at $p$ consists of the ordinary factors of $p+1$. Set $w(p)$ and $v(p)$ to the counts of 2 and 41 in its full factor list. The released theorem `Repeated41FactorizationCover.row` gives

$$
p+1=2^{w(p)}41^{v(p)}\prod\operatorname{ordinaryFactors}_F(p+1).
$$

If $q$ is a child, it divides $p+1$. Both $q$ and $p$ are odd, so the positive multiplier $(p+1)/q$ is even and at least two. Thus $2q\le p+1$, and $q<p$ since $q\ge2$. Whenever $p,q$ are in the core and $q\mid p+1$, the prime membership argument puts $q$ in this child list.

| Core vertex | Factorization of its successor | Count of 2 |
| ---: | --- | ---: |
| 3 | $2^{2}$ | 2 |
| 5 | 2 × 3 | 1 |
| 7 | $2^{3}$ | 3 |
| 13 | 2 × 7 | 1 |
| 127 | $2^{7}$ | 7 |
| 3301 | 2 × 13 × 127 | 1 |
| 163 | 2 × 2 × 41 | 2 |
| 1303 | 2 × 2 × 2 × 163 | 3 |
| 3361 | 2 × 41 × 41 | 1 |
| 8191 | $2^{13}$ | 13 |

Each factor in this table is 2, 41, or a member of the given core. Its primality is already among the hypotheses or part of the interface. Uniqueness therefore identifies the displayed row with the actual factor list up to permutation, preserving the count of 2. The numerical receipt independently checks the product and compares each count to the implemented dyadic expression $\log_2\gcd(n,2^{\lfloor\log_2 n\rfloor})$, for $n=p+1$.

The duplicate-free support and the raw balance give the complete ordinary cover and rule out $25\mid2^a+1$ by `Repeated41FactorizationCover.cover` and `no25_of_balance`. Primality of 5 follows from core membership. The residue of $a$ gives $a>0$ and $2^a+1\equiv 0\pmod5$, placing 5 among the binary roots. The root product identities then give binary product $2^a+1$ and twice the repeated-root product $41^e+1$. Removing the ten distinct known primes from $P$ gives a residual list $R$ with $P$ a permutation of `core10 ++ R`.

These deductions supply all inputs to `Repeated41ForestSplit.cover_cutoff`. Its first conclusion gives 3642 and its second gives the forest witness. For the registered refinement, the only integer in $[3642,3645]$ congruent to 2 modulo 4 is 3642, which is divisible by 3. The released theorem `Repeated41ForestSplit.no_three_cutoff` implements this last step.

## Verification boundary

This document supplies the mathematical composition. The original concrete Mathlib wrappers retain their earlier source hashes in the receipt. Their local retry terminated during dependency loading, and the execution host became unavailable before the new abstract composition could finish Lean checking. The finite rows above passed exact integer replay. The prerequisite factorization, forest, and residue theorems have previously published Lean receipts. The registered upper-bound problem remains open.

[Native attempts and arithmetic](native-retry.json) · [Arithmetic replay](verify_rows.py) · [Factorization cover](../../../../../lemmas/Repeated41FactorizationCover.lean) · [Root and successor products](../../../../../lemmas/Repeated41FactorizationRoots.lean) · [Factor membership](../../../../../lemmas/Repeated41SectorSeeds.lean) · [Forest cutoff](../../../../../lemmas/Repeated41CoverCutoff.lean) · [Registered residue](../../../../../lemmas/Repeated41RegisteredResidue.lean)
