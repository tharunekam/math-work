# Every positive input on a rank-nine curve

For (a,b,c)=(12768,48049,140449), the product (1+ax)(1+bx)(1+cx) is a square at exactly two positive integral inputs. They are x=1 with square root 9282950 and x=10 with square root 293538619.

The monic curve has abscissa X=abc x and equation Y²=(X+ab)(X+ac)(X+bc). PARI/GP found nine independent rational points and a matching upper bound. A separate calculation computed the local two-descent images at all ten bad primes. Its global space has 2048 squareclasses. The nine listed points and rational two-torsion represent all 2048. They therefore give a full-rank subgroup of rank nine. The disc, local images, all abscissas and ordinates, and the input classification are available in the two small JSON records.

## Height and logarithm bounds

The integer tests in `census_height.py` give Szpiro ratio below 10, absolute minimal discriminant at least 3, generator abscissa height below 10¹⁵⁰, duplication coefficient sums below 10⁶⁰, and the Hajdu–Herendi starting estimate log X<10²⁰⁰. Petsche's Theorem 2 gives canonical height greater than 10⁻²⁶ for every nontorsion point. The lattice norm is the square root of canonical height. Each generator has norm below 16 by telescoping the duplication inequality. A point of positive integral abscissa has norm below sqrt(log X+100).

In dimension r≤9 an open cube of side 10⁻¹³/3 lies in the open ball of radius 10⁻¹³/2 up to its boundary, and injects into the quotient by the full Mordell–Weil lattice. Its covolume exceeds (10⁻¹³/3)ʳ. Hadamard and Cramer's rule give index below 10^(15r), and coefficients in the multiplied point below 10^(15r) sqrt(log X+100). The torsion factor is bounded by gcd(20,24)=4 from good reduction at 13 and 17. The recorded period bound is ω>10⁻⁸.

With p=15r+3=138, the two stages use coefficient bounds 10²⁴⁰ and 10¹⁴¹. The unimodular integer bases reduce X first below 10⁴⁶³⁶ and finally below 10²⁸⁵⁴. After the first reduction sqrt(log X+100)<1000. These inequalities use the Gram determinant argument of [AllHeightCensus.md](AllHeightCensus.md). The two complete finite searches then checked 1198 norm candidates and verified the two square roots above. Positive torsion inputs are included in the final range.

FLINT/Arb and a separate integer-interval implementation independently enclosed all nine real elliptic logarithms at both scales. All eighteen floors agreed at 2412 and 1422 decimal places respectively. The full lattice bytes have SHA-256 e5641ff88d83ac9ec288039d7f3e91303c26f7b62d0354726781104445ac2e47.

Run `python rank_nine.py` to recompute the exact descent, logarithm lattices and Gram determinants. Run `node rank_nine_replay.mjs` to verify the eighteen integer floors independently. With the rank row from `wide-rank-nine-15352.json`, `wide_proof.proof(row)` also repeats both finite searches. The required arithmetic libraries are python-flint and SymPy. The constants use [Petsche, Theorem 2](https://nyjm.albany.edu/j/2006/12-16p.pdf) and [Hajdu–Herendi, Theorem 1](https://math.unideb.hu/sites/default/files/inline-files/ellracuj.pdf).
