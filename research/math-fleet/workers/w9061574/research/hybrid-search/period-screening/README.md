# Joint-period screening

Run `python3 screen.py`. It enumerates periods at most 250,000,000 of the displayed smooth forms divisible by twelve. For every candidate it collects every prime at most 400,000 whose joint order divides the period, and computes the upper estimate for ordinary prime fibers on the residual fifth/seventh-prime cut; it separately evaluates the stricter seventh-power correction. The computational criterion is an exact mass of at least one on the shortlisted bounded pool. It proves neither existence of compatible phases nor total coverage. A period whose smaller bounded pool passes may be investigated before full factorization. Excluding a period requires a complete prime pool or a separate proven bound on missing primes. The density formula comes from the hybrid obstruction at bc362b78a60273c1668c2318261402a7168ca533.

## Independent-character sieve and exact complete pools

`python3 independent.py --period-limit 250000000` and `python3 independent.py --period-limit 6000000000` add the complementary-event product for selected fibers whose character orders are mutually coprime and coprime to 84. The smaller sieve lists four periods reaching total mass one within its bounded prime set. This is only a necessary numerical screen. The four periods include exactly one that still reaches one for seventh powers.

Run `python3 complete_pool.py T ../projected_search.py pool.json` with GNU MP, SymPy and python-sat available. The program calculates the full integer gcd, multiplies back every prime power, supplies recursive Lucas primality certificates and recovers the two character logarithms for every prime. The complete pools contain 200 distinct primes at T=10,810,800 and 172 at T=7,207,200.
