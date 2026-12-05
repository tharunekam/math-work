# The defect-one equation with 17 in the odd support

Let m be a positive integer satisfying 4φ(m)=3m+1. Suppose the exact prime support of N=4φ(m) is {2,17,r}, where r is a prime distinct from 2, 5 and 17. Then r=7. Writing N=2^T 17^b 7^c in this remaining case, one has

* 5·29·113·137 divides m;
* 4 divides T and c, and 16 divides b, so N is a fourth power;
* T ≡ b ≡ 2c (mod 7), and 5T+2b+4c ≡ 0 (mod 17).

The assertion is conditional on an integer solution. It makes no existence claim for this remaining support. It concerns exact defect one at the single centre 3/4.

## The finite Euler-product certificate

The equation implies gcd(m,φ(m))=1, so m is squarefree. Each prime p dividing m is outside {2,17,r}, and p−1 divides φ(m). The ratio φ(m)/m=3/4+1/(4m) excludes 3 as a divisor of m. Also N≡1 (mod 3), so r≠3. Consequently every p|m has p−1=d=2^a17^j r^k with a≥1 and j,k≥0. The representation is unique. The totient sieve in seventeen-certificate.py checks all 1≤m≤25,000: the complete solution list is 1,5,85,21845, and their N are powers of two. For all remaining m the ratio lies strictly between 3/4 and 3/4+1/100000.

For a displayed finite set H of possible p, condition on the subset J of H dividing m. Put U=∏_{p∈J}(1−1/p). For all remaining admissible p, let M be an upper bound for their summed reciprocals. Then U(1−M)≤φ(m)/m≤U by the finite product inequality. For each fixed r compute M by starting with the exact sum of 1/d over all triples, 17r/[16(r−1)]. For d≤1,000,000 subtract 1/d whenever d+1 is composite, belongs to H, or belongs to {3,17,r}. Keep every other term. This bounds the required sum because 1/(d+1)<1/d, including for d above the cutoff. The accompanying self-contained Python certificate uses trial division and rational arithmetic. It retains a subset only if U>3/4 and U(1−M)≤3/4+1/100000.

| r | H | Exact M | Retained subsets |
|---|---|---|---|
| 7 | 5,29,113,137 | 285816948430271/15455216670867456 | all four together |
| 11 | 5,23,89,137,257,353 | 50497658341703/35261357938442240 | none |
| 13 | 5 | 1695342107831815/48775712189448192 | none |
| 19 | 5 | 712448580429041/51359704504860672 | none |
| 23 | 5 | 4500164384485875/134793711725314048 | none |

For r≥29, retain 5 separately. The sum of 1/d over k≥1 is 17/[16(r−1)]≤17/448. At k=0 the starting sum is 17/16. For 1≤a≤7, 0≤j≤2, subtract 1/d whenever d+1 is composite or belongs to {3,5,17}. The remaining bound is 587/36992. Including the factor 4/5 whether or not 5 divides m gives a uniform lower bound for the whole product of (4/5)(1−587/36992−17/448)=245009/323680>3/4+1/100000. This covers all primes r except for the listed cases and the excluded bases.

## Congruences at r=7

Each forced p divides N−1. The following entries give a primitive root g and the discrete logarithms of 2,17,7 modulo p, respectively. The certificate verifies the order of g and each modular power.

| p | g | log 2 | log 17 | log 7 |
|---|---|---|---|---|
| 5 | 2 | 1 | 1 | 1 |
| 29 | 2 | 1 | 21 | 12 |
| 113 | 3 | 12 | 5 | 8 |
| 137 | 3 | 10 | 38 | 42 |

For each row the dot product with (T,b,c) vanishes modulo p−1. The 29-row gives T+b≡0 (mod 4), and the 5-row then gives c≡0 (mod 4). The 113-row gives b≡4T (mod 16), hence 4|b. Thus 4|T and 16|b. Reducing the 29- and 113-rows modulo 7 gives T≡b≡2c (mod 7). Reducing the 137-row modulo 17, then dividing by two, gives 5T+2b+4c≡0 (mod 17). These conclusions apply for every exponent size.
