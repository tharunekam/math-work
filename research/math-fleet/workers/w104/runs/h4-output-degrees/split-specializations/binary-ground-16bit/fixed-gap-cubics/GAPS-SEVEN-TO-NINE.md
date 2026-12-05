# The two infinite cubic strips at gaps seven, eight and nine

For every $d=1+2^a+2^{a+b}$ with $a,b\ge1$ and $\min(a,b)\le9$, excluding the Kasami exponent $13$, the equation $(x+1)^d+x^d=y$ has six distinct solutions for some $y$ in every binary field of degree $m$ with $2^{m/2}\ge2(d-3)^2(d-5)+9$. The [preceding three strips](GAPS-FOUR-TO-SIX.md) and the [general smooth-neighbor reduction](../FIXED-GAP-PELL.md) give the proof outside the following finite data.

| Gap | Exceptional seed primes | Pell radicands | Indices | Largest | Upper and lower witnesses | Seed witnesses |
|---:|---|---:|---:|---:|---:|---:|
| 7 | 2, 3, 5, 7, 17 | 31 | 45 | 11663 | 85 | 19 |
| 8 | 2, 3, 5, 7, 11, 17, 19 | 127 | 117 | 1202851 | 228 | 17 |
| 9 | 2, 3, 5, 7, 11, 19 | 63 | 77 | 456191 | 147 | 22 |

The exact certifying prime degrees in the seed stage extend to 61. The largest bit index, 1,202,851, occurs at gap eight. The 460 residual witnesses resolve all remaining indices in both orientations. The 58 seed witnesses ensure that the exceptional-prime sets cover every omitted prime below the unconditional Hasse threshold. The independent verifier checks 3,108 original field inputs including all seed and residual certificates, together with field irreducibility, distinctness, noncriticality, Pell coverage and coprimality to the constant-degree bound. Run `python3 verify.py gap-7.json gap-8.json gap-9.json`.
