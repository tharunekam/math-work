# The 53-adic deficit of a level-18 seed component

For each component exponent $m=262144$ or $786432$, write $53^m+1=2\prod q_i$. Suppose each $q_i$ exceeds 1, divides $53^{786432}+1$, and satisfies $q_i\equiv1\pmod{524288}$. Write $q_i+1=2c_i53^{s_i}$. The theorem allows repeated factors and does not require primality. Put $S=\sum s_i$. The Lean theorem [SeedUniformBudget.component](../../../../lemmas/SeedUniformBudget.lean) gives the following bounds without an assumption on the number of rows.

| Component exponent | Bound on the sum of the row valuations |
| ---: | ---: |
| 262144 | $S+32\le262144$ |
| 786432 | $S+36\le786432$ |

If the entire 53-adic balance is $e=S+O$, with $m\le e$, [SeedUniformBudget.outside](../../../../lemmas/SeedUniformBudget.lean) gives $O\ge e-m+32$ and $O\ge e-m+36$, respectively. These are necessary conditions. To close the proposed level-18 obstruction by this route one still needs a complementary restriction on the contribution from factors outside this component.

## Proof

1. The factor product is 27 modulo 53. If every factor were congruent to either sign of 1, their product would have the same property. Thus at least one factor lies outside both classes. Its successor is coprime to 53 and its exponent is zero. [SeedProductResidue](SeedProductResidue.lean)
2. Every admissible factor exceeds 34,359,738,369. A kernel-checked computation excludes all 65,536 candidates $q=1+524288k$ up to this endpoint by computing coprime block products. An independent executable evaluation checks the modular residues throughout the same range. [Divisor bound](SeedProgressionBound.lean) · [Certificate](seed-progression-bound-receipt.json)
3. For every row, the residual cofactor is at least 1029. Consequently $q_i\ge2057\,53^{s_i}$. Reserving the stronger bound from step 2 for one zero row gives $2P\,2057^{k-1}53^S\le53^m+1$, where $k$ is the number of factors and $P=34359738370$. [Residual inequalities](ResidualFull.lean) · [Product bound](NonDonorBudget.lean)
4. Sort the valuations increasingly. Take a suffix with positive least exponent $b$, valuation sum $V$, product $B$, and let $A$ be the complementary product. Modulo $53^b$, every suffix factor is $-1$, hence $B\equiv\pm1$. Since $2AB=53^m+1$, it follows that $53^b\le2A+1$. The size bound $B\ge53^V$ gives $2A\le53^{m-V}$, so $b+V\le m$. [Suffix bound](SeedValuationSplit.lean)
5. Let $D=m-S$. The suffix bound gives $b\le D+\sum_{\rm earlier}s_i$ at every row. A positive row can at most double this running sum, and a zero row leaves it unchanged. If there are $t$ positive rows, this gives $m\le2^tD$ with $t\le k-1$. Combining this inequality with the product bound proves the two entries in the table. [Sorting and prefix theorem](SeedSortedBudget.lean) · [Numerical inequalities](SeedValuationGrowth.lean) · [Combined checker receipt](seed-uniform-budget-receipt.json)

The [single-row estimate](SingleDonorCap.lean) also proves $3s_i\le m$ and $2s_i+2\le m$ from an individual successor factorization and the residual bound. The [quadratic-class parity](SeedQuadraticClass.lean) and [sign-class count](SeedClassParity.lean) give separate restrictions on the residue distribution. The uniform bounds in the table use no quadratic reciprocity, external factorization claims, or conjectural prime-size assumptions.

To replay the assembled theorem, compile the supporting modules from this directory in import order with Lean 4.33.1. Include their object directory in `LEAN_PATH`, compile `lemmas/SeedUniformBudget.lean`, and run `leanchecker SeedUniformBudget` with the resulting object on the same search path. The receipt records the exact commands and source hashes.
