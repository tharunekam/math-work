# Inverting orders through 700 and complementary factors through 701

A composite witness has N=k⁴+1 and d=ord_N(3) dividing k⁴. Hence N divides 3^d−1. Its odd prime divisors are 1 modulo 8, since k has order 8 modulo each, and its 2-adic valuation is at most one. Put R=product over primes l dividing d of l^ceil(v_l(d)/4). Then R divides k. A candidate divisor N must satisfy N≡1 modulo R⁴. When d is even the integer k is even and N is odd.

The program multiplies the listed factors for every supplied cyclotomic component and checks each completed full factorization against 3^d−1. It splits the eligible prime powers into two halves, retains products whose residues are multiplicative inverses modulo R⁴, sieves fourth powers modulo ten small integers, and finally checks the integer fourth root. At d=672 the halves have 131072 entries each. Exactly 4882 pairs pass the congruence and four pass the residue sieve. None is k⁴+1 with k positive. The sieve discards no fourth powers. Across the 666 completely specified orders there are 927709 pairs after the congruence, and every Fermat hit is one of the primes 2,17,257,1297. The first missing order is 349. The 34 missing orders are 349, 373, 397, 443, 487, 523, 547, 551, 563, 569, 589, 593, 607, 611, 613, 617, 619, 623, 625, 637, 655, 657, 661, 667, 671, 677, 679, 681, 683, 687, 689, 691, 697, 698.

For each prime q dividing N write t=N/q. Then q divides 3^(t−1)−1 because k⁴=(q−1)t+(t−1) and q is prime to 3. If t is even, k is odd and is also prime to 3: every odd p dividing N has odd order for 3, so 3 is a square modulo p. As p≡1 modulo 8, quadratic reciprocity gives p≡1 modulo 3. The 2-part of N is exactly 2, whence N≡2 modulo 3 and 3 cannot divide k. It follows that ord_t(3) is prime to 6. This eliminates the otherwise incomplete t=626 since ord_626(3)=39. The other eligible t are handled by the complete list of prime divisors of 3^(t−1)−1. The arithmetic covers all 700 cofactors from 2 to 701.

components.json uses the Cunningham Project base-three minus and plus tables as trial divisors, retaining only checked exact products. The split of 3^(3a)+1 with odd a also uses the two factors 3^a+1±3^((a+1)/2) of 3^(2a)−3^a+1. The factor lists contain 2365 distinct terminal integers. Their new primality certificates are tracked separately. The previously checked bounds of 200 for orders and 350 for complementary factors stay in effect until the new primality audit finishes.

    node run.js arithmetic
    node run.js generate 0
    gp -q -f inverse-primes.gp > inverse-primes.log
    node run.js verify-log 0

Repeat the GP commands for shards 1 through 7. Each generated certificate is checked using primecertisvalid. The original existence assertion remains open.

Table source: https://homes.cerias.purdue.edu/~ssw/cun/pmain1126a.txt
