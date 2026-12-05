# Transposing the unit-slope and signature ledgers

Every three-mark subset of the full unit-slope, high-unit, signature and twelve published example ledgers was transposed. Two rounds produce 3,664 distinct primitive coefficient triples. All positive inputs through 10^100 have been determined for each of these triples. The largest count is five, on seven already known examples. The finite result applies to this specific closure under transposition.

### Which columns survive

Let a<b<c be the old slopes and x<y<z three old marks. Put g=gcd(x,y,z). The primitive transposed slopes are (x/g,y/g,z/g). Each old slope v supplies a candidate new input gv. Its new cubic value is (1+vx)(1+vy)(1+vz), which is directly tested with an integer square root. These three column products need not all be squares. Their product equals the product of the three old squared ordinates. As a consequence, if two column products are squares, the third is also a square. Marks inherited from different source rows were unioned and rechecked whenever their normalized slope triples agreed.

The source files contribute 14,315 distinct old slope triples after merging repeated rows. They give 3,762 pairs consisting of a source triple and a specific three-mark subset. Of these, 3,348 have no surviving column, 316 have one, and 98 have all three. Normalization leaves 3,624 distinct first-generation targets. All first-generation targets were projected, including the 3,245 with no inherited input. The input TSV of the unit-slope box records every model with at least three marks in its stated box. The high-unit rows beyond c=10^18 supply their recorded bounded-input marks, and do not carry an all-input claim at those original coefficients. The transposition census covers exactly the recorded rows regardless of their original search limits.

### Full projections and closure

For an isolated coefficient c let d be the squarefree part of 1+cx. Any prime of d must divide (c−a)(c−b). The other factors satisfy (1+ax)(1+bx)=d w². Hence U=2abx+a+b and V=2w satisfy U²−abdV²=(b−a)². The pinned norm solver tests every admissible squareclass and positive norm solution in the prescribed interval, and each resulting mark is verified by integer square root in the original cubic. The control script also checks consistency with every inherited mark. Primes in a factorization above 64 bits require a recursive complete p−1 Lucas certificate in project.py. The number of first-generation coefficient bits never exceeds 78, below the configured 85-bit budget.

The initial 6,000-stream limit deferred 50 projections. All fifty completed after more local tests. For each chosen modulus M retain d only if *some* residue x has both 1+cx and (1+ax)(1+bx) in d times the set of squares modulo M. The explicit list comprises 256, 81, 25 and small prime powers at the coefficient differences or coefficients. Additionally, at any odd prime p dividing b−a, if d is a nonzero quadratic nonresidue then 1+ax and 1+bx must vanish modulo p. If a vanishes there this is impossible. Otherwise the remaining factor is (a−c)/a, which cannot be a nonzero square modulo p in this case. These are necessary filters only. The surviving locally admitted d are tested by the same complete norm algorithm. Their counts and ordered-list hashes can be recomputed from the source. This finished 624,126 estimated streams and produced 48,362 norm records; 44 of the fifty models have no marks in range, and six have one. There is no outstanding budget-skip row.

Reusing 85 earlier exact projections and computing or extending 3,579 others gave the following result.

| Positive marks through 10^100 | Generation one | New in generation two | Total models |
|---:|---:|---:|---:|
| 0 | 2,886 | 8 | 2,894 |
| 1 | 585 | 1 | 586 |
| 2 | 65 | 0 | 65 |
| 3 | 63 | 22 | 85 |
| 4 | 20 | 7 | 27 |
| 5 | 5 | 2 | 7 |
| 6 or more | 0 | 0 | 0 |

The completed first-generation marks generate 193 three-mark subsets and 40 genuinely additional normalized targets. The second generation contributes 70 three-mark subsets, all normalizing to existing targets. Thus the finite closure is exact at the 10^100 input cutoff. Larger marks could lead to additional models.

### Positive results and source ties

* (6,11,391) gives 9,29,48,223364 although this particular transpose from (1,1568,18817) inherits zero columns. The four inputs were already present in math-work W10's Dec 4 05:46 checkpoint, file fresh-four-refinements-cf100.json.gz with Git blob 44d871b4f569b5ed2ae2a2f3de94b7c077b5730b.
* (3,29,237629) gives 1,11,2731,316075. Its transpose has three inherited inputs from (1,11,316075); 2731 is recovered by the Pell projection. All four appear in ../inverse/large-pell.jsonl through 10^60. The 10^100 range here is longer.
* (59,2927,4879) gives 1,529,3905,234301, previously listed in ../chebyshev/prior-models.json.
* The seven models with five inputs are (1,5,26), (1,10,1407), (1,11,316075), (1,24,97), (1,55,276), (3,19,7858099) and (5,24,3749). Each has earlier literature or repository coverage. summary.json gives the five exact inputs, ordinates and reused source file for each.

### Reproduction

From this directory, restore the sibling sources pinned in prerequisites.sha256. The JSONL ledgers are archived compressed with deterministic gzip. The raw first-pell ledger preserves the initial 50 cost deferrals; merge their corresponding refined-pell records by exact coefficient key. The verification script validates this reconciliation, directly checks each mark and all regenerated descendants, and compares the refined solver with brute-force integer square tests on 92 tracks through input 550. It never counts the deferrals as empty solutions.

```sh
python -B transposition.py > transposition.json
python -B project.py first-generation.jsonl first-pell.jsonl
python -B refine.py
python -B iterate.py
python -B verify.py > summary.json
```

Alternatively, decompress all five archived JSONL files into this directory and run verify.py. Already complete rows are reused by the projection scripts when their raw output files exist. The old source corpus, all transpositions, shared roots and resulting positive witnesses are bound to exact hashes below. No claim about arbitrary triples or all possible integer inputs follows.
