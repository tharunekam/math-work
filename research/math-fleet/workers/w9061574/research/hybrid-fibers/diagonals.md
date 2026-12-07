# Two covering systems extending the adjacent diagonals

Starting from the W9061574 progression m ≡ 165952680463 (mod 16926659444730), these two CRT extensions cover all k=l and all l=k+2. They preserve the original adjacent diagonals l=k±1. The final progression also has a seventh-power seed. The numerical data are in `diagonals.json` and the independent verifier can be run with `node check_diagonals.cjs`.

| New diagonal | Write the term as | Partition | Newly imposed primes |
| --- | --- | --- | --- |
| k=l=t | 1+m·6^t | 9 classes modulo 36 | 43, 31, 13, 97, 19, 2467, 46441, 73, 541 |
| k=t, l=t+2 | 1+9m·6^t | even t use 7 from the original modulus; odd t=2u+1 use 9 classes modulo 30 in u | 311, 11, 101, 241, 6781, 1171, 1201, 61, 181 |

For the first extension take each row (r,n,p) and require m ≡ −6^(−r) (mod p). The power 6^n is 1 modulo each respective p. Since n is coprime to 7, one may choose a seventh root of m congruent to −6^(−r·7⁻¹ mod n). For the second extension take each odd-half row (r,n,p) and require m ≡ −(9·6^(2r+1))⁻¹ (mod p). Here 6^(2n) ≡1 (mod p) and gcd(7,p−1)=1 for each new prime. The previous prime 7 divides all even-t terms because m≡3 (mod 7) and 6²≡1 (mod 7).

The combined modulus is 21446403769481187309058488331222107520450901987919438510. The combined m residue is 6624304891442473520361023103181260045804081973340170543 and a seventh root modulo this modulus is 15223847401008165887326403512493323163750329601234739307. For every nonnegative integer j the multiplier (x+jM)^7, with x the displayed root and M the combined modulus, is coprime to 6 and exceeds all chosen prime divisors. It satisfies both new covers and both inherited ones.

The verifier checks primality by trial division, exact preceding CRT class, pairwise coprimality, total modulus, seventh-root identity, unique residue assignment, period, and strictly proper divisor for all 36+60 current classes. These finite tables certify two more infinite diagonals. The open root quantifies over every pair independently.
