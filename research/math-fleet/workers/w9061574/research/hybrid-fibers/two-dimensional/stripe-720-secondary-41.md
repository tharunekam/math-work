# A full exponent square at step 1,801,800

There are infinitely many multipliers $m$ coprime to 6 which retain all 166,289 earlier assigned phases and make
\[
m\,2^{9+1{,}801{,}800u}3^{1+1{,}801{,}800v}+1
\]
composite for every pair of nonnegative integers $u,v$. The new congruences use 122 distinct fresh primes. Their common CRT modulus has 720 decimal digits. The earlier 91-prime and 93-prime packets at step 3,603,600 use different phase assignments. The square here has four times their density.

The first 100 rows cover 6,714 of the 6,724 physical states given by the two parameter parities and the two physical exponent residues modulo 41. At each of the ten uncovered states, take the least representatives $K,L$ of the physical exponents in the corresponding pair of exponent progressions. Every exponent pair in that state has the form $K+SU,L+SV$, where $S=2\cdot1{,}801{,}800\cdot41$ and $U,V$ are nonnegative. The eight binary and two ternary repairs partition the full residual parameter planes. Each uses parallel lines with all intercepts in its field. The verifier checks real powers of 2 and 3 at every one of the 6,724 main states and all 50 secondary points and checks periodicity for each actual divisor.

Every new phase has an explicit root for the product of primes from 43 through 2,000 except 59. These roots combine with the existing roots for this degree over the earlier disjoint prime moduli by CRT. We may choose a root congruent to 1 modulo 6 and larger than every actual divisor, and set $m$ to the indicated power. Thus every verified divisor is strictly proper for the whole exponent progression.

```bash
python3 stripe_720_power_centers_export.py /tmp/w74-7735.json
node stripe_720_secondary_41.mjs /tmp/w74-7735.json
```

The Lean certificate uses `Secondary41Data.lean` and `Secondary41.lean` with the common `StripeCertificate.lean` support. Its finite proof branches only on the ten uncovered primary states. This packet covers the exponent square above. The complement remains relevant to the full Erdős 203 problem.
