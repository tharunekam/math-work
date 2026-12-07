# Exact affine hulls of the 720-stripe survivors

For the 260 rows in `stripe-720-density.json`, 27 of the 25,920 coarse exponent cells still have uncovered points. **No fresh prime coprime to the current CRT modulus can cover all survivors in even one of these 27 cells**, whatever multiplier residue is assigned at that prime. This concerns augmenting the fixed 260 rows. Different phase assignments and jointly acting families of new primes remain available.

Write the points in a coarse cell as `k=k₀+4320u`, `l=l₀+4320v`. The JSON lists 130 actual uncovered witnesses across the 27 cells, together with the joint period of the old row predicates in each of them. Their differences and the two period translations span a lattice with basis `(B,0),(C,D)`. The witness points force every universal new divisor to respect this lattice. The checker also verifies the converse geometric statement: every survivor belongs to the coset spanned by these witnesses. It uses the exact CRT counting method on the two congruences defining that coset. Eight different lattice bases occur.

Suppose a fresh prime `p` covers every survivor for some multiplier residue. Every witness and its translations by the two existing periods must obey the same equation `2^k 3^l ≡ -m⁻¹ mod p`. In particular the residue of `m` at `p` is a unit. Primes 2 and 3 already divide the CRT modulus. At every other prime the ratio of two witness monomials is well defined, including for negative exponent differences. The two lattice generators therefore force

```
2^(4320 B) = 1 mod p
2^(4320 C) 3^(4320 D) = 1 mod p
```

The integer gcd of the two left-hand sides minus one is computed for each basis. These eight positive integers have between 49 and 95 decimal digits. Repeatedly removing divisors already used by the 260-row CRT leaves exactly 1 in every case. Consequently no prime coprime to the existing modulus can meet the necessary condition. The calculation covers all primes, with no sieve cutoff.

Run `python3 stripe_720_hulls.py` beside `stripe_720_density.py` and the two JSON inputs. The verifier enumerates all surviving coarse cells, tests the 130 witnesses, reconstructs all Hermite bases, checks the exact hull membership of every survivor, and computes the full integer gcds.
