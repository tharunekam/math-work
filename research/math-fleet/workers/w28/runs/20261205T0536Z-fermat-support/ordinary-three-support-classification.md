# Complete classification for three-prime supports with both odd bases at most 31

Both numerical witnesses correspond under n=3m to classical examples in A050474. The restriction for the exhaustive calculation below is on the prime factors of n+1. [References](../20261205T1626Z-classical-support/classical-Lehmer-comparison.md)

Let N=4φ(m)=3m+1 have exactly three distinct prime divisors, written 2, r, s with r<s≤31. Then r=11, s=29 and the complete list is

| m | prime factorization of m | N |
|---:|---|---|
| 27,874,645 | 5·17·353·929 | 2^18·11·29 |
| 2,330,987,557,377,365 | 5·17·353·929·83,623,937 | 2^36·11²·29² |

In particular N=2^T·7^b·11^c never occurs for positive b,c. There is no bound on any exponent in the hypothesis. The companion `ordinary-three-support-certificate.py` certifies all 36 pairs taken from 5,7,11,13,17,19,23,29,31. The prime 3 cannot divide 3m+1.

## Finite Euler intervals

The equation gives gcd(m,N)=1. Thus m is squarefree, since p²|m would imply p|φ(m) and p|m. It is odd, and φ(m)/m=3/4+1/(4m) excludes 3|m. Every p|m is consequently different from 2,3,r,s and has p−1=2^a r^e s^f with a≥1 and e,f≥0. This follows from p−1|φ(m). Also m>2 makes φ(m) even, so m≥ceil((8rs−1)/3).

For a height H enumerate 1≤a≤H and every r^e,s^f strictly below 2^H. Write r^u and s^v for the first omitted powers. Outside this finite box the total reciprocal mass is at most

    [rs/((r−1)(s−1))]·[2^(−H)+r^(−u)+s^(−v)].

This follows by applying 1/p<1/(p−1) and summing three geometric strips. Within the box discard 3,r,s, proper small multiples of primes below 150, and candidates that fail either the base-two or the base-three Fermat congruence. Each rejected value is forbidden or composite. Retained candidates above a cutoff P are added to the tail. The initial tail and each added reciprocal are independently rounded upward in units of 10^(−45). Because P<2^H every outside-box value exceeds P.

At a node in the sorted list of retained candidates up to P, put D=∏p and A=∏(p−1) over the selected entries. The Euler ratio of a consistent solution is in [U(1−Q),U], with U=A/D and Q the rigorous remaining reciprocal sum, using ∏(1−u)≥1−Σu. Reject U≤3/4. If no further factor occurs, m=D and it must satisfy 4A=3D+1 with rs|3D+1. Record every such D before testing larger completions. In every larger completion, m is at least D times the next list candidate, or D(P+1) if the list ends. With M the maximum of this bound and ceil((8rs−1)/3), reject U(1−Q)>3/4+1/(4M). The comparisons are exact integer inequalities. Composite survivors cannot remove the path of a real solution, on which D is a product of actual prime factors.

## Congruences for the three unrestricted exponents

Write X=(T,b,c). For a prime candidate p distinct from 2,3,r,s, membership p|m is equivalent to 2^T r^b s^c≡1 mod p. When available, an independently verified modular row consists of a generator g of exact order n=p−1 and three powers w=(w₁,w₂,w₃) with g^w₁=2, g^w₂=r, g^w₃=s modulo p. The code verifies g^n=1 and g^(n/q)≠1 for each q|n, whose full factorization is known from the grid. This proves both the exact order and primality, as the unit group then has at least p−1 elements. Digit lifting and the Chinese remainder theorem find the exponents; exponentiation checks every returned value. If no generator is found in the finite trial range, the candidate gets both ordinary Euler branches and imposes no modular conditions.

An included certified candidate requires w·X≡0 mod n, whereas an omitted certified candidate forbids the same congruence. The initial lattice enforces N≡1 mod 3. The initial forbidden row encodes N≡1 mod 9, which would give 3|m. The element 2 generates the units modulo both 3 and 9. Allowing arbitrary integer X in this lattice enlarges the search.

Given a basis Bᵢ of the current lattice, take aᵢ=w·Bᵢ mod n. For a pair a₀,aⱼ with aⱼ nonzero, let d=gcd(a₀,aⱼ) and find x,y with xa₀+yaⱼ=d. Replace the basis pair by xB₀+yBⱼ and (a₀/d)Bⱼ−(aⱼ/d)B₀. This determinant-one change leaves evaluations d and zero modulo n. After reducing both other entries, multiply the first basis vector by n/gcd(n,a₀,a₁,a₂), using the original evaluations for this index. The resulting basis generates precisely the sublattice satisfying the new equation. The code checks the congruence on every basis vector and checks the determinant ratio. If that lattice forces any forbidden row, the inclusion branch is impossible. If the current lattice already forces the proposed row, the omission branch is impossible. Enforcement is simultaneous across primes, with no independence assumption.

## Exact results

Running `python3 ordinary-three-support-certificate.py` exhausts 36 supports in 15,653 nodes. For 35 pairs it uses H=64 and P=10^16. At (7,11) there are 204 sorted candidates, 2,563 visited nodes and 1,646 modular prunes, with no possible completion. At (11,29) the higher precision H=80, P=10^19 gives 191 candidates, 1,014 visited nodes, 489 modular prunes and exactly the two displayed values. No run reaches an unresolved terminal interval. The script tests the primality of all displayed m-factors by trial division and verifies both exact totients and the full N factorizations. Its per-support output is preserved in `ordinary-three-support-stdout.txt`.
