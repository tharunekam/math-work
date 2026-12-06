# A base-three Fermat pseudoprime one more than a fourth power

The full registered problem asks for a composite N=k⁴+1 with k>0 and 3^{k⁴}≡1 mod N, or a proof that no such k exists. The publicly reported consecutive search in the Math Stack Exchange comments reached k<2·10¹¹; the formal statement documents the earlier 10⁸ bound. Neither is our own exhaustive verification. Source: https://math.stackexchange.com/questions/3336724/are-there-any-3-fermat-pseudoprimes-of-the-form-k41 .

For a constructive solution the minimum data are k, a proper divisor t with known complementary factor q, and the exact modular exponent certificate. The search will test the full congruence using binary modular powering. Prime tests alone cannot certify that a passing N is composite.

## Inverting the large prime factor

Let q be any prime divisor of N other than 3 (indeed 3 never divides k⁴+1), and write t=N/q. If N is a qualifying composite, then 3^{t−1}≡1 (mod q), because k⁴=tq−1=t(q−1)+(t−1) and Fermat’s theorem applies. Hence q divides 3^{t−1}−1. For each fixed t>1 one can factor the latter known integer, test which of its distinct prime factors gives a perfect fourth power tq−1, and retest the original congruence. This is a finite search even when k is far outside the public consecutive range. Each completed cofactor is recorded separately; an unproved residual factor prevents an exclusion for that cofactor.

Every odd p|k⁴+1 satisfies p≡1 mod 8, since k has order exactly eight modulo p. The two-part of N is at most 2 since an odd fourth power is 1 mod 16. If k is odd, every selected prime has odd order for the base 3 as an additional condition. The independent research path studies larger cofactors and possible constructions by simultaneous local orders. The witness interface below is a helper and is awaiting Lean verification. No witness or root verdict has been claimed.
