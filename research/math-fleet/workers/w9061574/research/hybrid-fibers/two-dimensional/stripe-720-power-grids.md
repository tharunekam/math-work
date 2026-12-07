# Perfect-power grids on the 1,431-prime moving stripe

The original ordinary factors leave a nonempty periodic set in each of 25 affine cells on the stripe `l=720t`. A single explicit progression of multipliers can now protect an additional **0.4893913456444% of the previously missed pairs in each cell**, using 82 odd-power identities simultaneously. For these fixed ordinary phases, even after a common translation, every multiplier retains **at least 99.4521590799%** of the previous gap density in each cell when all its odd-power and Sophie Germain identities are applied. Both percentages are relative to the uncovered set of that cell.

Run `python3 stripe_720_power_grids.py` in this directory. The checker reads the earlier 260-factor, closed-cell, hierarchy, first-fresh, and tree certificates. It verifies the primality, logarithms, old residues and activity of all 1,431 rows, the 25 witnesses, the phase search, and both density calculations.

## Exact construction

Write `A,m` for the modulus and canonical seed of `stripe-720-first-fresh.json`. Let

$$
L=1{,}145{,}061{,}267{,}962{,}677{,}534{,}909{,}440{,}000
$$

be the least common multiple of the character orders. Both coordinates `k,t` may be shifted by `L` without changing any ordinary hit. Take the product `Q` of every prime from 41 through 499 except 59. All 82 are coprime to `2L`. The old unit satisfies `m^(2L)=1 mod A` from its character representations and its residue 1 modulo 6. Put `u=Q⁻¹ mod 2L` and `z=m^u mod A`. Every multiplier `(z+Aj)^Q` for positive `j` preserves the ordinary phases. The 7,110-digit CRT root has decimal SHA256 `2a3e4e5e0a629977def1f3a66a2841ffe0767658d722bf89955f7a1707612b5c`, without a terminating newline.

If a chosen prime `q` divides both `k,t`, the corresponding expression is `1+y^q` with `y>1`, and `1+y` is a proper divisor. On each previously missed set, the two coordinates modulo `q` are independent and uniform by CRT because the set has period `L` in both coordinates; the coordinates for different `q` are independent as well. The **exact** relative fraction added by these designated grids is

$$
1-\prod_{q\mid Q}(1-q^{-2})=0.0048939134564442\ldots .
$$

The same construction works for every finite set of odd primes coprime to `2L`.

## All translations and all power degrees

Consider a common integer translation `(k,t)↦(k+s,t+v)` of the old ordinary patterns. A new multiplier `M` matching the translated rows obeys `M≡m·2^s·3^(720v) mod p` at each old factor `p`. Negative shifts have their usual meaning in the unit group. A binomial odd-power grid for `q` requires `M` to be a `q`th power and `q` to divide both `k,720t`. Composite odd exponents contribute a subset of a prime-exponent grid. The Sophie Germain grid requires `M` to be a fourth power and `k≡2 mod 4`, since `M` is coprime to six and `720t≡0 mod4`.

For a row `(p,e,a,b,c,g)`, the multiplier residue is `−g^(as+720bv−c)`. If `q` is odd, minus one is a `q`th power. At primes with `q|(p−1)` and `g^((p−1)/q)≠1 mod p`, the necessary and sufficient local test is therefore the linear equation `as+720bv=c mod q`. All other primes impose no condition. The checker tries every `(s,v) mod q` for the prime divisors of `L`, and all 16 translates for fourth powers using the direct unit-group test.

| Odd degree dividing L | 3 | 5 | 7 | 11 | 13 | 17 | 19 | 23 | 29 | 31 | 37 | 59 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Minimum incompatible primes | 14 | 72 | 431 | 293 | 260 | 177 | 87 | 26 | 1 | 158 | 0 | 0 |

The corresponding minimum for fourth powers is 258. Since a cube fails in every translate, any matching positive multiplier exceeds one and has finitely many prime power degrees.

The degree 37 adds no new points. The active ordinary factor 223 has `2^37=3^(720·37)=1 mod 223`, and 37 divides 222 exactly once. Its stripe image lies in the order-37 subgroup, whose intersection with the subgroup of 37th powers is trivial. Activity gives a pair with `−M⁻¹=2^k3^(720t) mod 223`. When `M` is a 37th power this forces `M=−1 mod 223`. Every 37-grid point already hits 223.

There is exactly one row with order divisible by 59, namely `(1181,1180,835,177,145,7)`, and `59²∤L`. In any coarse cell fix all primary coordinates other than 59. Every old factor except 1181 is now constant with respect to the 59-primary coordinates. If the slice has uncovered points, its allowed 59-primary options number either `59²` or `59²−59` because the 1181 equation has nonzero horizontal coefficient modulo 59. The 59th-power grid removes at most one of those pairs for every possible translate. At least `3421/3422` of any previously uncovered slice consequently remains.

For each remaining prime degree `q∤L`, the grid occupies `1/q²` of the remaining periodic set. All such primes are at least 41 and differ from 59. The code bounds their reciprocal-square sum, rounding each term for primes up to 100,000 upwards in units of `10⁻¹²` and adding `1/100000` for the integer tail by integration. The union bound gives the following retained relative density in **every** old gap, uniformly over the permitted translate and multiplier.

$$
\frac{3421}{3422}\left(1-\frac{5187698417}{10^{12}}\right)
=\frac{3403252883715443}{3422000000000000}>0.99452 .
$$

Twenty-four of the previous witnesses already survive the latest two added primes. In the twenty-fifth cell the replacement witness is `(k,l)=(18926632528308720422825451,13627175420382278102913207600)`. The code directly tests all 1,431 row congruences at all 25 witnesses. Each uncovered periodic set thus has positive density. The conclusion concerns the specified congruence and algebraic certificates. Unlisted divisors of individual integers and systems with altered ordinary phases remain open.
