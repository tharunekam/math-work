# Excluding arithmetic rays of two-coin payments

This proof uses the registered positivity, unique-shortest-payment and unbounded-gap hypotheses for MO 489584. The successor-ratio hypothesis is unnecessary for this implication. The Lean files in this directory are auxiliary modules. A successful per-module receipt with the current source hash records verification.

## From ties to a bounded difference fiber

Two different two-term payments of the same positive total force that total to be a denomination. Any optimum has at most two terms. Two terms contradict uniqueness and zero terms contradict positivity of the total.

Suppose a positive difference d occurs at three lower endpoints a<b<c. The ties for (a+d)+b and (a+d)+c give denomination sums a+b+d and a+c+d. Two more ties give both c+(a+b+d) and c+(a+b+d)+d. In each tie the indicated alternatives are genuinely different, using a>0 and b<c. With a,b fixed, iteration gives the full denomination progression c+t(a+b+d). For a progression c+tq of positive step, choose a gap after a denomination x of length c+q. The term c+(⌊x/q⌋+1)q falls strictly above x and at most x+c+q. Thus every positive difference occurs at most twice.

## An integral form of the sparse counting obstruction

Write M(X) for the number of denominations strictly below X. At most 2L unordered denomination pairs have positive distance at most L, hence at most 4L ordered pairs do. In a finite set below a², its m(m−1) ordered distinct pairs all have distance at most a², yielding m≤3a for a≥1.

For a contradiction suppose M((Cz)²)≥z for every positive z, with fixed positive integer C. Set K=8C, N=4K²+1, Z=3K³K^N+1 and L=Z². Work only with coins below (K^N)²L. Partition the line into consecutive bins of length L. If a bin contains m points, its ordered distinct-pair count is m²−m. All bins together spend at most 4L such pairs.

For i from zero through N−1 put b=K^i. The contiguous block of bins from index b² inclusive to (Kb)² exclusive contains M coins. The upper counting bound at its left endpoint gives at most 3bZ earlier coins. The lower counting bound at its right endpoint with z=8bZ gives at least 8bZ coins counted up to that endpoint. Thus M≥5bZ, and in particular M≥2bZ. The upper bound at the right endpoint gives M≤3KbZ.

Let E be the sum of the ordered distinct-pair counts across the bins of this block. Cauchy–Schwarz gives M²≤(Kb)²(M+E) because there are at most (Kb)² bins. Since (2bZ)²≤M², cancel b² to obtain 4Z²≤K²(M+E). The choice of Z gives K²M≤3K³bZ≤Z², so L≤K²E. Summing the N disjoint blocks would require NL≤4K²L, contradicting N=4K²+1.

Finally suppose all n=c+tq, with q>0, admit a payment using at most two coins. Put C=c+4q+2. For z≥1, all (z+1)² sums corresponding to t<(z+1)² lie strictly below X=(Cz)², since (z+1)²≤4z². These distinct sums are all x+y for x,y in the set consisting of 0 and the denominations below X. Therefore (z+1)²≤(M(X)+1)², implying M((Cz)²)≥z for all z. The preceding contradiction applies. An eventual ray becomes a full ray after shifting c.

## Files

- `CoinDifferenceBound.lean` gives the tie lemma, progression contradiction and fixed-difference multiplicity bound.
- `SidonAnnuli.lean` gives the finite ordered-pair budget, the square interval upper bound and the shared bin-energy inequality.
- `SidonThin.lean` gives the integral counting obstruction with explicit finite parameters.
- `NoTwoCoinRay.lean` converts actual registered multiset representations to a sumset lower bound and combines the preceding modules.

For replay use `python3 check.py MODULE` in dependency order. Compiles use the common runtime's exclusive lock. A source file without a current exit-zero receipt is a draft.

All four source files now have matching exit-zero kernel receipts. The final result is `IndependentCoins489584.RankTwo.no_two_coin_ray` in `NoTwoCoinRay.lean`, with source SHA-256 `dc7c7021241664102ff68da137ac4c0cf39d16f793eb06b178eb63a73a4ed045`. Its axiom report lists only `propext`, `Classical.choice` and `Quot.sound`. The verified receipt is `NoTwoCoinRay-receipt.json`.
