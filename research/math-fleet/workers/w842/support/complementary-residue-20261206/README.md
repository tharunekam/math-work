# Joint-residue slab refinement: all totals for m ≥ 14,995,373

This independent support proof strengthens the root worker's [56,063,259 threshold](https://github.com/tharunekam/math-work/blob/3a6dd67da007f47d5150390db401aeab0a9b5bff/research/math-fleet/workers/w842/paired/large-target-sieve/affine-strip/LOCAL-INTERVALS.md). It uses its already established rainbow-bipartition/affine-plane construction and the [uniform far-range proof at 626m](https://github.com/tharunekam/math-work/blob/ea01c7c82a26bf1823565bbe9f9c241338088907/research/math-fleet/workers/w842/paired/affine-grid/direction-cycle/uniform-626.md). Credit Ranđelović, arXiv:2512.04233, for the preceding bipartite method, and the root worker for the affine-plane slab lemma and quantitative far range. The change here is a joint-complement CRT certificate, not a new independent proof of the full conjecture or a Lean verdict.

## Sufficient joint-residue condition

Fix K=626 and the 24 distinct primes a listed in the source, from 631 through 787. Write A=787 and a₀=631. A row (e,q,z) has q prime, u=e−q−2, z≥u, z+2≤e, Aq<u, q²≥e, and (a₀−1)u>(K−1)e. Let W be the integers L in [u,z] divisible by no prime at most A. For each prime a in the list, define Bₐ as the residues g mod a for which there is no L in W with L≡−g mod a. In particular 0 belongs to every Bₐ.

The new condition is simply that **no positive integer g≤(K−1)e lies in every Bₐ modulo a**. Unlike the preceding all-residue slab test, no single modulus needs a completely filled nonzero residue table.

For any z+2≤m≤e and m<c≤Km, take g=c−m. The condition supplies some a and L with L+g divisible by a. Set b=(L+g)/a and r=m−1−L. Then 1≤r≤q+1 from the interval bounds; b>q since L>Aq; and b<L≤q² since g≤(K−1)e<(a₀−1)u≤(a−1)L. Also gcd(L,a!)=1. Place a first-class anchors and b distinct second-class points in F_q². Use private colors on the cross edges, r fresh colors surjectively on the q+1 directions of the second class, and a single baseline on all other edges and the infinite tail. More than q points see each direction, since otherwise they meet each of the q parallel lines at most once. The complete palette has 1+ab+r=c colors. The number of anchors a+b≤ab+1≤c also fits the registered bounded representation n≤2c.

Any infinite clique has palette size 1+xy+d, where x≤a, y≤b, d≤r. If it equals m, xy≥L>Aq and hence y>q, so all r direction colors occur and xy=L. This is impossible: x=0 is excluded by L>0, x=1 contradicts y≤b<L, and x≥2 has a prime divisor ≤a≤A that cannot divide L. This proves the same coloring consequence as the preceding slab lemma, now under the weaker joint condition.

## Exhaustive certificate

For three distinct selected primes p,q',r', enumerate their bad-residue triples and compute the unique CRT representative t modulo P=pq'r'. Enumerating t+kP in [1,625e] gives every possible joint failure exactly once before the remaining 21 bad-residue tests. Exclude t=0 itself, not its positive multiples. Full sieve and sequential CRT lifting are used in generator mode. The independent replay uses an odd-only sieve, a rotated order of selected primes, and the symmetric CRT expression. Both enumerate every candidate satisfying the first three bad sets for their respective ordering. A candidate is rejected only when at least one other bad-set test is false. No random sampling or heuristic positive verdict is used. All calculations in these fixed rows are within uint64_t (even the sum of three residue-times-CRT-basis products is below 3·787⁴).

Start at e=56,063,258, immediately below the prior verified all-c cutoff. Adjacent rows satisfy next e=z+1, so the intervals [z+2,e] are consecutive. Every one of 2,531 rows passes both enumeration modes; the final lower target is 14,995,373. The two algorithms checked 7,078,151,524 and 8,293,257,694 candidate positive gaps respectively. These are candidate occurrences in CRT filters, not distinct target values or Lean theorems. No row required expanding its initial witness window.

Combining these exact slabs for m<c≤626m, the preceding upper threshold for m≥56,063,259, and the prior uniform c≥626m construction gives every c>m≥14,995,373. This leaves smaller targets open except where separately covered by existing finite/symbolic research.

## Reproduction and exact native evidence

```sh
g++ -O3 crt-slabs.cpp -o crt-slabs
./crt-slabs generate 15000000 counted.csv
# Compare the exact endpoint triples, then run the independent check.
cut -d, -f1-3 counted.csv > regenerated-endpoints.csv
cmp crt-endpoints.csv regenerated-endpoints.csv
./crt-slabs verify crt-endpoints.csv
```

Compiler: Debian g++ 14.2.0-19, with assertions enabled (no -DNDEBUG). Generator exit 0 in 21.90 s; independent verifier exit 0 in 24.53 s. The first execution of the verifier was interrupted by the process limit; the separate complete execution supplies the recorded successful result. Original source SHA256 cfb94b382cdce9fa5ce2c16b07a9ee239e407fc15c15400fe3859e04073107a4. Exact native endpoint file 60,750 bytes, SHA256 edd8fa8b9c07a498085fc4309d5ff7cce0d8e652ef10e5ff445b2fb600821215. Full native counted CSV 78,602 bytes, SHA256 894e596e0d1e0a5bc3c50717fabb45d3a166a97b0bd4d934d367d93e435b7b6e, regenerable from the archived source. The endpoint file is the exact input consumed by the second check.

No changes are made to the active root worker branch, publisher intake, signed priorities or canonical files. The result is ready for the owner's independent mathematical review and later formalization.
