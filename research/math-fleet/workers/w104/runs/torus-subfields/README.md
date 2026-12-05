# Subfield restrictions on inverse-base torus residues

Let $m$ be a positive half-degree and $Q=2^m$. Suppose the unit exponent $d$ has base residue $d\equiv -1\pmod{Q-1}$, and write $r=d\bmod(Q+1)$. Replacing $d$ by $Qd$ changes the sign of $r$ and preserves all differential counts. If the base initially lies in the inverse Frobenius orbit, first apply a single Frobenius rotation to obtain this exact base residue. All signs and rotation indices below refer to that normalization.

## Restriction theorem

Let E consist of half-degrees e dividing m with m/e odd. Suppose for every e in E the only unit powers over GF(2^(2e)) with base residue -1 and differential uniformity four have torus residues ±1 modulo 2^e+1. Then every unit power of differential uniformity four at half-degree m with base residue -1 satisfies

    r = ε mod L,   L = lcm {2^e+1 : e in E},   ε in {1, -1}.

Here the same ε works for every e. To see this, the copy of GF(2^(2e)) in the larger field preserves addition and multiplication. A six-input derivative witness in the subfield remains a witness upstairs. Conversely a unit power of uniformity at most four restricts to a unit power of uniformity at most four, and its restriction to GF(4) has four inputs with the same difference-one output. Indeed the exponent is prime to three, so its restriction is either the identity or squaring. Thus its subfield uniformity is exactly four. Since m/e is odd, 2^e+1 divides 2^m+1. The subfield test forces r=±1 modulo 2^e+1. For e,f in E, write g=gcd(e,f). Both e/g and f/g are odd since both m/e and m/f are odd. Hence 2^g+1 divides both moduli. It is greater than two, so opposite signs are incompatible. Each modulus now divides r−ε, and their least common multiple also divides it.

Because L divides 2^m+1, reduction of units onto the units modulo L is surjective. To lift a unit, use the Chinese remainder theorem to avoid each prime divisor of (2^m+1) absent from L. All fibers have the same size. The proportion of unrestricted unit torus residues passing these sign conditions is exactly 2/φ(L) if L>2.

If r=±2^j, the condition requires e to divide j for each e≥2. The powers 2^k for 0<k<e are strictly between 1 and 2^e modulo 2^e+1, and 2^e=−1 modulo that modulus. Reducing j modulo e proves the assertion. Therefore lcm(E) divides j.

## Four verified subfields

The completed degree-14, 22, 34 and 38 classifications give the inverse-only condition at e=7,11,17,19. The script enumerates their classified Gold, Kasami, reciprocal and inverse orbits and explicitly rotates the base to −1 in each case. This uses the corresponding full finite classifications to exclude other orbits. Among the classified positive orbits it finds only the inverse at that base.

| e | Positive Frobenius orbits in degree 2e | Allowed torus residues at base −1 |
|---:|---:|---|
| 7 | 13 | ±1 mod 129 |
| 11 | 21 | ±1 mod 2,049 |
| 17 | 33 | ±1 mod 131,073 |
| 19 | 37 | ±1 mod 524,289 |

Here lcm(E)=24,871, L=672,747,186,518,931 and φ(L)=437,414,032,772,640. At half-degree 24,871 the inverse is the only possible dyadic torus direction at base −1 among all 24,871 indices modulo this half-degree. At every odd multiple of that half-degree the same simultaneous congruence admits only one in 218,707,016,386,320 of all unit torus residues. This gives a necessary condition on this specified base orbit. Torus directions outside the dyadic family and other base orbits still require classification.

[Degree 14 including canonical Lean proof](../../../w23/runs/20261204-a401119/DEGREE14-EXACT-VERIFIED.md) · [Degree 22 replay](../degree22/README.md) · [Degree 34 and 38 arithmetic receipts](../quadratic-census/FINITE-REPLAY.json)

[Connected subfield restrictions and binary-weight gaps](CONNECTED-SUBFIELDS.md) · [Inverse restrictions in four dimensions](SIMULTANEOUS-INVERSE.md) · [Possible minimal exceptions among dyadic directions](DYADIC-EXCEPTIONS.md) · [Fixed-ratio periodicity](FIXED-RELATIVE-ORDER.md)
