# A203529 research checkpoint, 3 December 2026

**The root conjecture remains open.** The all-prefix result obtained here proves divisibility at the prime $2$. Exact computations found no counterexample for the first 100,000 prefixes. There is no Lean proof of the registered root, canonical submission, or upstream acceptance from this work.

## Source and scope

For the first $n$ positive nonprimes $c_1,\ldots,c_n$, with $c_1=1$, the question is whether $\prod_{j=0}^{n-1}j!$ divides $\prod_{1\le i<j\le n}(c_i+c_j)$. The source uses zero-based `Nat.nth` at index $i-1$. The offset agrees with the original quotient definition and its program. [A203529](https://oeis.org/A203529) · [Source comparison](../../research-scout/w05-dec3-0422-source-audit.md)

| Input | Immutable revision or object |
|---|---|
| Canonical source snapshot | `cd105ec85d5dfe6166122facd7a9717d69100793` |
| `statements/oeis-a203529.lean`, originally merged in #36463 | Git blob `b8f487b97918d543996bd760cf1a0119fc1e127b` |
| `reductions/oeis-a203529.R1.lean`, merged in #134104 | Git blob `11cc15293c1549562cf0223fd9a665926b1560a0` |
| Available Lean toolchain | 4.33.1, compiler `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| Available formal-conjectures / Mathlib | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` / `0df444a360eaa60ab8c11dca51a86af692955474` |

## Verified ranges

For $q=p^r$, let $P_q$ count pairs of distinct indices whose values sum to a multiple of $q$, and let $D_q=\sum_{j=0}^{n-1}\lfloor j/q\rfloor$. The original condition at $p$ compares the sums of these quantities over all positive $r$. The canonical reduction uses the stronger sufficient condition $P_q\ge D_q$ at each individual power.

| Range | Evidence |
|---|---|
| $1\le n\le5000$ | Two independent algorithms agree on 1,796,864 prime valuations and 1,955,387 nonzero-denominator prime-power tests. Neither found a deficit. |
| $1\le n\le100000$ | A sweep through $c_{100000}=110486$ checked 512,971,848 prime-power inequalities with nonzero denominator contribution. All passed, with minimum gap zero. This certifies 504,803,463 prime-valuation inequalities via the sufficient per-power criterion. |
| $p=2$, all $n\ge1$ | The digit-sum proof covers every cutoff $X=c_n\ge65536$. Exact computations cover all 58,993 nonprime cutoffs below 65,536. The direct residue computation gives numerator valuation 1,761,373,570 and denominator valuation 1,739,597,584 at $X=65535$. |

The binary proof and its first finite calculation were reviewed by a separate reviewer. The author also rederived the constants and reran a second algorithm that directly counts the actual valuations through the finite range. The receipt records both commands, source hashes, standard output, standard error, and exit status. This establishes the full valuation inequality at 2; the term-by-term higher-power statement in R1.H1 is stronger. [Search and arithmetic](../a203529-search/results.md) · [Binary proof](binary-valuation.md) · [Independent review](../a203529-search/binary-independent-review.md) · [Second calculation](binary-valuation-audit.md) · [Run receipt](binary-verification-receipt.json)

## Remaining odd-prime range

Write $t=\pi(X)=X-n$. The elementary residue lemmas cover all odd $q\ge t$. They also cover odd $q\ge\max(8,\lceil4t^2/n\rceil)$ when $n\ge32$ and $t\le n/8$. Asymptotically the upper range includes odd $q\ge(1+\epsilon)t^2/n$ for every fixed $\epsilon>0$. At the lower end, the Siegel–Walfisz argument gives eventual nonnegativity of full odd-prime valuations for $p\le(\log X)^A$ with fixed $A$. Its unspecified onset leaves a finite gap beyond the explicit computation.

For unbounded $X$, the results leave odd primes between these lower and upper ranges, with $t^2/n\sim n/(\log n)^2$. The actual distribution of the removed primes across opposite residue classes enters already when $X=kp$ and $p^2>2X$. In that regime only the first power can contribute. An explicit surrogate deletion at $X=21100$, $p=211$, preserves the actual count of missing values and all composite multiples of $2,3,5,7$, yet gives a valuation deficit of 4,025. It is a counterexample to that proposed proof strategy. The alternative deletion differs from the primes and says nothing adverse about the conjectured inequality at that cutoff. The same obstruction works for any fixed finite wheel. [Odd ranges](../a203529-search/range-review.md) · [Residue audit](../../research-scout/a203529-residue-audit.md) · [Fixed-wheel obstruction and necessary prime-pair bound](odd-residue-obstruction.md)

## How an actual counterexample could be certified in Lean

1. Record an explicit nonprime cutoff $X$, its count $n$, a prime $p$, and an exact full valuation deficit. Count every $p^r\le2X$; even powers with zero denominator contribution may increase the numerator. If $p^2>2X$, prove that cutoff once to remove every higher power.
2. Import `OMAStatements.S_oeis_a203529`. Use the decidable predicate $Q(m)=(0<m\land\neg m.\mathrm{Prime})$. The lemma `Nat.nth_count` turns a certificate of $Q(x)$ and $\mathrm{Nat.count}\ Q\ x=i-1$ into $c(i)=x$. For a large prefix, build one ordered enumeration of the filtered interval $[1,X]$, prove its size and identify its entries by these ranks. This avoids a separate proof term and a new primality scan for every occurrence of $c(i)$.
3. Reindex the unordered-pair sum by that enumeration. Compute complementary residue counts with a bounded recurrence or a compact checked histogram. For each modulus, subtract diagonal self-pairs before halving. Use `Nat.factorization_prod`, prime-power divisibility, and Legendre's formula to identify the two full valuations. One can reuse the ideas of the canonical reduction; its private helper names are inaccessible to an importing module.
4. Show the two products are nonzero. Apply `Nat.factorization_le_iff_dvd` to turn the assumed divisibility into an inequality at the exhibited prime. The strict deficit contradicts it. The root declaration is `theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a203529.main)`. The concrete certificate would require a kernel check against the genuine inputs and the canonical submission checker.

No arithmetic counterexample has been identified. The outline has not been implemented or benchmarked. The companion manifest is checked from the workspace root with `sha256sum -c candidates-review/a203529-lean/RESEARCH-SHA256SUMS`.
