# Exact elliptic group search on the fixed-(1,8) Pell family

The input ledger contains 64 curves from each of two Pell orbits. On the curve with coefficients `(1,8,2t²−1)`, the known positive inputs are `1,r,z,s` from `../family.py`. Take their positive ordinates and the additional affine point `(0,1)`. The identity of the elliptic curve is the point at infinity. The five-point run tested all 128 curves, including the one with the extra control mark omitted from its generators.

| Run | Curves | Generators | Coefficient L1 bound | Words up to sign, including zero | Finite abscissae tested with torsion |
|---|---:|---:|---:|---:|---:|
| Original marks | 128 | 5 | 7 | 459,776 | 1,836,391 |
| Original marks and 666 at t=3771 | 1 | 6 | 13 | 289,563 | 1,158,161 |
| After adjoining rational halves | 128 | 6 or 8 | 6 | 2,549,702 | 10,167,325 |
| After adjoining rational halves, 666 included | 1 | 9 | 9 | 731,282 | 2,923,587 |

The 128-curve runs each returned exactly the four familiar inputs on every curve. Both runs seeded with 666 returned exactly the five familiar inputs. For that parameter the coefficients are `(1,8,28440881)`, the fifth input 666 has ordinate 259474339, and the four input marks are 1, 609960, 3555109, 20720703. This is a finite word search across specified subgroups and halfpoints. It gives no bound on the full Mordell–Weil group or its other integral abscissae.

## Exact arithmetic

Set C=8c, where c=2t²−1, and use u=Cx and v=Cy. The roots of the monic cubic are −8,−c,−8c, with coefficient A=8+9c on u² and B=C(9+c) on u. Choosing the first nonzero coefficient positive loses no abscissae since rational 2-torsion is self-inverse. For each word testing its abscissa and its three shifts covers the entire rational 2-torsion subgroup. For a root e, the shifted abscissa is e+(e−e′)(e−e″)/(u−e). An infinite or torsion input leads only to infinity or a nonpositive torsion abscissa. The enumerator omits these cases from the finite-test counts. Different words and passes can represent the same point.

For a point represented as (X/Z²,Y/Z³) and an integral generator (U,V), write the rational slope as N/(ZD) by dividing both VZ³−Y and UZ²−X by their positive common gcd and choosing D>0. The next abscissa is X′/D² with X′=[N²−(X+(A+U)Z²)D²]/Z². Its ordinate numerator is Y′=N(UD²−X′)/Z−VD³. The code checks each exact division and handles doubling separately. In reduced input coordinates Z is coprime with the difference UZ²−X. The output numerator is coprime with D because N and D are coprime. Scaling u by s² and v by s³ permits rational generators while preserving the positive integer test in the original coordinate x.

For halfpoints the code enumerates every binary subset of generators together with two independent rational 2-torsion points. For each finite subset sum P, it checks whether each u(P)−e_i is a rational square and uses a signed triple of square roots with product −v(P) to obtain a rational half. It verifies 2Q=P by exact addition. Binary row elimination identifies independent masks, with `independent_masks` storing their echelon forms. To keep the extra word search small, it omits halves congruent up to sign and torsion to an explicitly tabulated old word of length at most two. The exact fractions and original mask for every added half are in the division receipts. Internal identities and index claims about the full rational point group are unnecessary for this finite calculation.

The independent audit recomputes every returned point from its signed word with Python rational affine arithmetic, checks every positive square root directly in the original cubic, checks the number of coefficient vectors and compares six complete small-radius runs. The calibration input is adjoined in the two control runs, and does not emerge independently in the other two searches.

## Provenance and replay

The previously examined historical `regular-family-search/generate.py` is included verbatim. Its `pell4` construction has b=2 and n²−5m²=4. Its other three templates do not generically have b=8. This distinguishes the constructions. Individual low-height curves may also be present in the team's older general surveys. [Historical source](https://github.com/tharunekam/math-work/blob/9d5189ed44b9f253aad8357b15bcaef7de1d9dfe/research/math-fleet/workers/w10/runs/20261204T0458Z-mo511399-six-square-values/regular-family-search/generate.py)

Run `bash run.sh` in this directory with Python 3, a C++17 compiler, and GMP. Input ledger and family code hashes are recorded in `audit.json`. The six full output tables are gzip-compressed in `tables.tar.gz`; the runner also regenerates them directly.
