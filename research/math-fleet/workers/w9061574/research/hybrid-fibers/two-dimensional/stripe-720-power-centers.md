# Joint perfect-power grids on the entire exponent plane

For this centered construction, at least **185848419096853/213084064972800 = 87.21835634240242%** of all (k,l) in the entire nonnegative exponent plane are certified composite. The same prime-square counting method also proves **9908040807169/11364483465216 = 87.18425995774619%** for the original, unshifted multiplier progression using ordinary divisibility alone. The moving 720-stripe bound is preserved in both cases. All numerical proportions below are lower bounds for a single progression evaluated using finite periodic congruences.

Let E be the product of the 290 primes r from 41 through 1999, with 59 omitted. It has 828 decimal digits. The construction prescribes a compatible residue for a root x modulo each of 91,937 distinct primes, plus x=1 modulo 6. Every root x in this CRT class large enough that x^E exceeds these primes gives a single multiplier m=x^E coprime to 6. All 7,735 existing ordinary multiplier phases are retained. The 84,202 exterior primes retain their earlier low-order characters and have their common high centers shifted to the exponent pair (0,0) in the global (k,l) coordinates. This new arithmetic progression of roots is different from the original progression of multipliers.

## Construction and proper factors

For an ordinary prime p, its target g^c has order dividing the recorded joint order n. The 13 primes dividing these n are disjoint from the prime factors of E, so sign and inversion leave a multiplier of order dividing 2n. Set its local root to the local multiplier to the power E inverse modulo 2n.

For an exterior prime p with independent coordinate q, put h=ord(<2^q,3^q>) modulo p. It divides 4320. The original low character of its target is b, which already has order dividing h. The new target b raised to q inverse modulo h lies in the same low subgroup and its q-th power is exactly b. In case h=1 the target is simply 1. At the high coordinate this target is the identity for every exterior prime, so the lines of each q-pencil now meet at (0,0). Its signed inverse multiplier thus has order dividing 2h, coprime to E. The same inverse-exponent construction gives its local root. Distinct modulus primes and 6 are coprime, so the CRT supplies arbitrarily large x satisfying all prescriptions together.

The companion script verifies the 91,937 distinct sorted tuples (p,root,multiplier,ordinary-or-exterior), all local root powers, and both exterior components. Its SHA256 over newline-terminated ASCII rows is 890b3d7c247c2411d6649225093e24dd564d38989770f21be9daf5bce509ba58. The SHA256 of the decimal exponent is bb78532e52fcc5afbacdfae43163b87a2de158163d231ca1d695d51f63cf563b.

For a degree r dividing E, any k,l divisible by r give 1+m·2^k·3^l=1+z^r with positive z=x^(E/r)·2^(k/r)·3^(l/r)>1. Since r is odd and greater than one, z+1 is a strictly proper divisor. The arithmetic prime divisors are strictly proper once m exceeds the largest certified prime. On each low-order tile and each q≤2000 outside the 13-primary support, the active pencil lines and the algebraic grid have precisely 1+s(q−1) points in the q² plane, including the case s=0. Changes of pencil center preserve the earlier conditional pencil counts on the 720 stripe as well.

## Extra ordinary phases with prime-square remaining order

For a tile k=a+Tu, l=b+Tv, let q^j be the remaining order of an ordinary affine character after division by gcd(n,T). The checker handles j=1 and j=2. A character of order q yields a line in (u,v) modulo q. An active character of order q² projects to a line in the same plane. Above every point of its projection, exactly one q-th of the q² lifts satisfy it. This follows from the residual primitive linear equation in the next two q-adic digits: at least one coefficient is a unit modulo q. If A is the cardinality of the exact union of the ordinary q-lines and B is the union size after also including the projected q²-lines, the conditional density protected by this field is at least (q*A+B−A)/q³. A projected point already in A needs no further factor. All primary coordinates and the exterior q are independent after the coarse tile is fixed. The remaining arithmetic and upward rounding are as in the companion whole-plane replay.

Run `node stripe_720_power_centers.mjs 2520` for the largest numerical interval certificate. Use `node stripe_720_power_centers.mjs 2520 --ordinary` to replay the 87.1842% bound for the original unshifted construction. To replay the CRT roots from the full authenticated 7,735 ordinary rows, export them from the existing stripe verifier with the following commands in this directory. The phase exporter reconstructs the independently authenticated prefix and subsequent six phase files, verifies the sorted roster SHA256, and writes the exact ordinary rows.

```sh
python stripe_720_power_centers_export.py /tmp/w9061574-7735-ordinary.json
node stripe_720_power_centers.mjs --roots /tmp/w9061574-7735-ordinary.json
```

The Lean source records the three local group-power identities. The large finite union counts and numeric CRT fingerprint are independent computational certificates.
