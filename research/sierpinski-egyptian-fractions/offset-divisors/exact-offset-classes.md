# Exact obstruction for the denominator at offset 19

Let p and n be positive, with p ≡ n (mod 19), and restrict p to the seven rows in the registered modulus-19 mask. At x=4n the two bounded divisor tests ask for u,v dividing 4n with 19 dividing u+v or u+pv. In the original application p=20n−19.

The fixed denominator fails exactly when all divisor residues of n lie in at least one of the following sets. Each set really occurs as the entire divisor-residue set, so none can be reduced.

| p mod 19 | Allowed divisor residues | Example n |
| --- | --- | ---: |
| 1 | 1, 7, 11 | 77 |
| 1 | 1, 2, 4, 5, 8, 10, 12 | 1426 |
| 2 | 1, 2, 4, 5, 8, 10 | 230 |
| 7 | 1, 7, 11 | 121 |
| 8 | 1, 2, 4, 8 | 46 |
| 10 | 1, 2, 4, 5, 10, 12 | 124 |
| 11 | 1, 7, 11 | 49 |
| 12 | 1, 5, 10, 12 | 145 |

For the forward implication, the previously verified complementary-divisor row check restricts every d dividing n. In row 1 the exceptional residues 7 or 11 cannot coexist with a divisor in residues 2, 4, 5, 8, 10, or 12. For a conflicting divisor a with complement e=n/a, one of a,e multiplied by 1, 2, or 4 cancels a multiple of the cubic divisor modulo 19. No coprimality or divisibility of the product of these two chosen divisors is needed. Conversely every divisor of 4n equals s*d with s in {1,2,4} and d dividing n. The eight tables each avoid both the opposite and the weighted opposite residues. This proves an equivalence for every size and both tests, including composite n.

The independent JavaScript replay exhausts multiplication of a divisor-residue mask by an additional prime residue, using all 18 nonzero residues and retaining its original mask. It traverses 3,107 reachable (divisor-set, product-residue) states, with 2,929 different divisor sets. Exactly 23 states fail in the seven rows. Inclusion leaves the eight maxima above. The script reconstructs all divisors of each displayed n from its explicit prime factorization and checks the exact extremal set.
