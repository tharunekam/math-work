# Review of the A070251 certificate

On 2 December 2026, the four compiled statements were compared with Michael De Vlieger's comments of 15 January 2025 and with the archived project statement. The product uses precisely the positive integers at most $n$ that share a nontrivial divisor with $n$ and fail to divide $n$. [OEIS A070251](https://oeis.org/A070251)

| Theorem | Review |
| --- | --- |
| `squarefree_clause` | Every composite $n>16$ supplies a divisor $d≥2$ with $d²$ dividing $a(n)$. Prime inputs give the empty product, and the proof checks every smaller input. A separate kernel check verified $a(8)=a(9)=6$ and that 6 is squarefree. This resolves the source's assertion about the **value**. |
| `composite_dvd_unrelated_factorial` | Both lower bounds and the exception agree with the registered third clause. Odd composites admit two factors at least 3. For an eligible even composite, split its composite half and group 2 with one factor. Distinct factors $d,m$ provide $n-d$ and $n-m$. Equal factors $d≥5$ provide $n-d$ and $n-2d$. The remaining eligible equal-factor input is 16, checked by the kernel. |
| `prime_support_initial_segment` | Positivity and closure under smaller primes give exactly an initial segment of the primes, including the empty segment when $a(n)=1$. [OEIS A055932](https://oeis.org/A055932) |
| `twice_prime_conjectures` | The hypothesis is prime $p>3$. Six is an unrelated factor of $2p$, supplying 2 and 3 to the product. The prime $p$ divides neither an unrelated factor nor their product. These observations prove each of the claimed gcd and radical relations. |

For the four positive theorems above, `#print axioms` independently returned only `propext`, `Classical.choice`, and `Quot.sound`. All four imported together in a single Lean invocation. The final Squarefree module additionally names the two exact values and the squarefreeness of 6 as `a_eight`, `a_nine`, and `six_squarefree`. Its retained axiom log shows the same three permitted axioms for the first two and only `propext` and `Quot.sound` for the third.

## Combined conclusions

- `divisibility_iff` classifies all inputs above nine. The positive direction in the entry supplies divisibility for every composite other than twice an odd prime. Conversely, for prime input the product is 1. For twice a prime, the larger prime divides the input and cannot divide the product.
- `source_conjectures_resolved` records the known failure of the powerful-value claim, the squarefree-value characterization and its witnesses, the composite divisibility claim, the initial-segment property, and the three gcd and radical relations for twice a prime greater than three. It also records that the larger prime misses the product. The explicit counterexample at 35 is credited to the earlier contributor. The OEIS phrase “often in A025487” supplies no frequency or density predicate. [Earlier counterexample](https://github.com/lefttosolve2/open-math-agents/pull/30401)
- A byte comparison confirmed that the final certificate includes the complete namespace body of each of its seven component files exactly once, in dependency order. At the time of this source review, the four positive theorems had individual local Lean checks. The combined file and its two concluding theorems still awaited a compiler run after the runtime reset. This review establishes no upstream verification or merge.

## Canonical statement guards and written argument

The guards were compared with the statement fetched from canonical commit `36a1e5b04e2f550804d200ac54ec3d9ad97cba93`. The two product definitions coincide after unfolding `A070251.S`. The source guard uses reflexivity for this equality, and each theorem then uses the original canonical product explicitly. The four guarded conclusions preserve the source hypotheses and witnesses. The additional equivalence quantifies over all natural inputs above nine. No proof refers to the canonical conjecture's `main` declaration. This was a source comparison while the compiler was being recovered.

The accompanying README's proof arguments agree with the formal statements. Independent direct enumeration gives the factors 6, 10, 12 and 14 at input 16. Their product is 10,080, equal to 16 times 630. Direct enumeration also gives 6 at each of 8 and 9, and 18,522,000,000 at 35.

## SHA-256 of the reviewed sources

| File | SHA-256 |
| --- | --- |
| Common.lean | `b93fde5c69780819c666856f37ac92ea6a946d1358efa5350c316f5e656bca18` |
| Divisibility.lean | `881541b97c3344af886bbca2c7e23379c7ca83388816fafffdffa98e0f308c54` |
| Squarefree.lean | `ecad938fd702cdec0f712932beb9a72b1154eb3cdd062e1b7d69e71c9ed8fada` |
| PrimeSupport.lean | `eeea1559ca9b97243cb818d091ff2ee7b3ce70b588d0a08c9788c9ddf0d84384` |
| Semiprime.lean | `8d00f0a48f90f6fa0c6802607862bb8593aa9f6c5bee1d68b06874ed860f323c` |
| KnownCounterexample.lean | `0993d516101e735aa9122d362f1390bc50dbe3abc62690ac960d07dc7b491d0a` |
| Conclusions.lean | `20ee0d391e5f632f900a925e23b2ee5623d77c8f6d05b672ec7d72d343aae90b` |
| A070251.lean | `f04d82248c27f7294f0d877ec67094ab416e6cd1a225a9e991cd9a36a70b7682` |
| PositiveGuards.lean | `b435df10f63c75d9782a8f55d727bded8964e3f674dbb0f165e434e3a6fcb6df` |
| Archived project statement | `fdbe58d7a49d5d6bcb4f84f9ada7e8a81861409ddb786ac377ea4dfd4352955f` |
