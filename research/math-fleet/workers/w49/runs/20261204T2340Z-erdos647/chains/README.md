# Cunningham-chain endpoints for Erdős 647

The 93 published input records yielded seven wheel-admissible seeds and 102 distinct endpoints above 2·10¹³. The independently generated search produced 489 chains of length at least six and 2393 wheel-admissible endpoints. All 2495 endpoints failed. Every eligible endpoint is disjoint from the previous two affine families, the quadratic family and the previous near-10²⁴ wheel interval. The inputs contain source URLs and the discoverer where recorded.

| Cohort | Endpoints | First failures by shift |
|---|---:|---|
| Published seeds | 102 | 2→1, 3→89, 5→11, 7→1 |
| Generated seeds | 2393 | 2→104, 3→2016, 4→25, 5→227, 6→21 |

For a chain pⱼ=2ʲU−1, with U=p₀+1, set nₛ=2ˢU for 0≤s<L. Then nₛ−2ⁱ=2ⁱpₛ₋ᵢ for every 0≤i≤s. Each prime cofactor here is odd, so τ(nₛ−2ⁱ)=2(i+1)≤2ⁱ+2. Every potential endpoint above 2·10¹³ must be a multiple of 360360. Its odd part 45045 must divide U. The published record set consists of the small/record rows selected from the PZKT listings and all five initial first-kind length-15 primes given in section 4.3 of the paper by Sorenson and Webster. The seven eligible published seeds are independently certified through the entire recorded chain length. See the [record tables](https://www.pzktupel.de/CC/cc.php) and [original paper](https://www.ams.org/mcom/2020-89-324/S0025-5718-2020-03501-7/S0025-5718-2020-03501-7.pdf).

For independently generated seeds take U=1309542023790·(17v+9) for 1000001031≤v≤1134218758. Then U≡3 mod 17, and all 2ˢU lie outside the residues 0 and 16 used in the two earlier affine and quadratic searches. Check 2ʲU−1 for j=0,…,5; extend each surviving chain as long as its terms are prime. Of 134217728 initial v, exactly 1084189 survive sieving by all primes through 4000. An independent strong base-two test certifies that 1083700 of those have a composite term. Recursive Lucas–Pocklington proofs certify the remaining 489 chains and the exact factorization of every shifted predecessor used in an endpoint decision. The replay checks the wheel, every guaranteed dyadic divisor count, each first failure, and independently refactors the two best examples with SymPy. In total it verifies 17461 distinct prime certificates.

The best published endpoint is 5410609860961013090867292487680 from the 16-term chain starting at 1320949673086184836637522579, with s=12. Its successive divisor counts are 2,4,4,6,6,8,16. The seventh predecessor is 7·67·153259·75274415074313602064063. The best generated endpoints pass the first five shifts. Of the 1536 generated endpoints with s≥3, which automatically pass the dyadic shifts through 8, 187 pass shift 3, 18 pass shift 5 as well, and none pass shift 6 as well. The analogous counts among 91 published endpoints were 12, 1, and 1. These observed frequencies describe the tested cohorts.

Install Python, NumPy, SymPy and GNU coreutils factor. Run `python3 search.py` and `python3 replay.py` in this directory. The steps produce `result.json`, `evidence.json.gz` and `replay.json`. The uncompressed evidence SHA-256 is `90d3c11222c4b9fe9c296ab117e066f511d9369239076675e970dfcde01b0a17`.
