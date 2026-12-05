# Unconditional restrictions on every unit exponent at multiples of 240 and 720

Let $d$ be any unit modulo $2^n-1$ whose power map on $\mathrm{GF}(2^n)$ has differential uniformity four. There is no assumption on its binary weight, base restriction, or torus slope. For every positive multiple $n$ of 720 there is one integer $t$ for which

$$
d\equiv -2^t\pmod{\mathrm{lcm}(2^{36}-1,\;2^{40}-1,\;2^{48}-1,\;2^{60}-1)}.
$$

Exactly 720 unit residues modulo this least common multiple meet the condition. In any dimension divisible by 720 this retains exactly one in 33,381,161,655,838,957,484,805,980,160,000,000,000 unit exponents before testing the full derivative.

## Why every surviving restriction must be inverse

Restrict the power to any even subfield degree $k\mid n$. The exponent remains a unit modulo $2^k-1$. Every six-input derivative witness in the subfield is also a witness in the full field. The subfield derivative already has four equal outputs on GF(4), where a unit power is the identity or squaring. Thus the restricted power also has uniformity exactly four.

The complete finite classifications in degrees 40 and 48 give only the inverse orbit. The degree-36 classification permits in addition the Bracken–Leander exponent $1+2^9+2^{18}$ and its inverse. A candidate for the degree-36 restriction must agree with the inverse orbit after further restriction from degree 48 to degree 12. The Bracken–Leander exponent reduces to 577 modulo 4095, with three binary ones. Every inverse rotation in degree 12 has eleven binary ones. The reciprocal is also excluded because inversion preserves the orbit of the inverse power. Hence only the inverse orbit remains in degree 36.

Likewise degree 60 has three possible orbits. Restrict to the common degree 20 with degree 40. The Bracken–Leander exponent $1+2^{15}+2^{30}$ reduces to 33793 modulo $2^{20}-1$, with three binary ones. The inverse rotations there each have nineteen. The power and its reciprocal are both excluded. These deductions use the complete finite classifications as inputs.

## Why the rotations have one common index

Write $d\equiv-2^{t_k}\pmod{2^k-1}$ for each forced inverse restriction. For degrees $a,b$ put $g=\gcd(a,b)$. The modulus $2^g-1$ divides both moduli, so $2^{t_a}=2^{t_b}$ modulo $2^g-1$. Its multiplicative order for the base 2 is $g$ whenever $g\ge 2$, because no smaller positive power of 2 reaches $2^g$ and can equal 1 modulo $2^g-1$. For $g=1$ there is no compatibility condition. Consequently $t_a=t_b$ modulo $g$ for every pair. The generalized Chinese remainder theorem supplies one $t$ modulo the least common multiple of the degrees. Conversely every such $t$ passes all of these inverse restrictions. Distinct indices modulo the least common multiple give distinct residues, again by the orders of 2 in the individual moduli.

If $U$ is the least common multiple of the field orders, reduction from all units modulo $2^n-1$ onto the units modulo $U$ is surjective with equal-size fibers. The following are exact proportions for passing the specified restrictions. Additional full-field derivative tests can eliminate further exponents.

| Forced inverse degrees | All multiples of | Fraction of unit exponents passing |
|---|---:|---:|
| 40, 48 | 240 | 1 / 1,689,817,516,395,724,800,000 |
| 36, 40, 48 | 720 | 1 / 8,514,733,612,855,565,117,030,400,000 |
| 36, 40, 48, 60 | 720 | 1 / 33,381,161,655,838,957,484,805,980,160,000,000,000 |

## Incorporating four more completely classified subfields

Take $n$ divisible by 17,907,120, the least common multiple of 720, 14, 22, 34 and 38. For the four additional degrees $2e$ with $e=7,11,17,19$, the full counts are respectively 13, 21, 33 and 37 Frobenius orbits. Every unit orbit has length $2e$. Exactly half of its exponents have each of the two possible residues modulo 3, since multiplying by 2 exchanges them. The 720 allowed inverse residues for the first four fields also split equally modulo 3.

The gcd of the field-order moduli for two different additional degrees is exactly three. Their gcd with the combined previous modulus is also three, by $\gcd(2^a-1,2^b-1)=2^{\gcd(a,b)}-1$. The generalized Chinese remainder theorem therefore lets these choices be combined freely once their common residue modulo 3 is fixed. In particular the necessary subfield conditions are independent as proportions among units, and the resulting fraction is exactly

$$
\frac{481}{7100437977618846305769716812977900173376186482688000000000000}.
$$

The numerator before simplification is 5,969,034,030,960 distinct allowed residues modulo the joint least common multiple. The accompanying integer-only replay factors the individual field orders, verifies the common-index counts and the two Bracken–Leander restrictions, and computes all the fractions. The result concerns a necessary condition; the exact universal sequence still requires a classification of the surviving exponents.

[Degree 36](../degree36/README.md) · [Degree 40](../quadratic-census/FINITE-REPLAY.json) · [Degree 48](../degree48/DEGREE48.md) · [Degree 60](../degree60/README.md) · [Four additional finite inputs](README.md)
