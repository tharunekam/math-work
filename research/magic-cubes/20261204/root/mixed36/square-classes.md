# Square values on the right-hand side of the genus-four models

Write N=721·35929·35208. For each of M₀=5208,342,N/27 let C=12N/M₀³ and write C=c(u/v)² with c positive and squarefree. On W²+3=C s⁹, the right-hand side is a rational square precisely when s=c(m/n)² for coprime positive integers m,n. Reduce c⁵u/v=A/B. Multiplying by J² with J=Bn⁹ yields U²−V²=3J², where U=Am⁹ and V=JW is an integer since its rational square is integral. Therefore (U−|V|)(U+|V|)=3J². The positive factors give 2U≤3J²+1. This proves an effective upper bound for m at every fixed n, with no numerical ceiling on the original s, q or cube roots.

For n≤512 the exact bound gives 9,988 and 2,235 numerator presentations on the first two covers, and 6,891,359,314 on the third. The residue conditions for V² eliminated all coprime candidates. The program uses all primes between 5 and 439, skipping primes dividing n. At each other prime its test is precisely that A²(m/n)¹⁸−3B² is a square, including zero. Chinese remaindering only skips residue classes excluded by a necessary condition. The larger original search on s of height at most 30,000 did not cover the very large numerators allowed by this calculation. In particular the matching square class gives no positive integral s whatsoever: integrality forces n=1 because c is squarefree. This restriction concerns only the case C s⁹ is square.

    node square-classes.cjs > replay-square.json
    cmp square-classes.json replay-square.json
