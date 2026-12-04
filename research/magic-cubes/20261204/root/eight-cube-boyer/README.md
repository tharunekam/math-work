# Full rank-four search from Boyer's eight-cube near-solution

Christian Boyer's published near-solution has semi-magic sum 241,801,435 and
eight cubic entries; its ninth entry is 235,788,435, which is not a cube.
Source: Boyer's contribution to [Puzzle 412](https://www.primepuzzles.net/puzzles/puzz_412.htm).
Reindexing the entries into an additive grid gives cube roots

    51       72    115
    unknown  618   619
    162      165   178

The unknown entry is fixed by the eight entries, so simply filling that hole
cannot solve the problem. Instead retain the complete first and third rows
and look for a different rational middle row. The second and third entries
of such a row are lower/upper roots on

    upper³ − lower³ = D = 1,147,627.

The first entry must have cube `lower³ − 240,597`. A positive rational triple
with all nine entries distinct would give a full target witness.

## Complete ambient rational group

The direct Fermat curve has short Weierstrass model
Y²=X³−432D² and minimal model

    y²+y=x³−8,890,072,185,121.

PARI/GP gives four independent points and matching rank bounds four. More
directly the exact Elkies–Rogers 3-isogeny matrix in `selmer-upper.json` has
four rows, three columns and rank one over F₃, giving the unconditional upper
bound 4. The basis and full local computation are in `rank.gp/.txt`.
The eclib saturation calculation gives index bound 10 and actual index one
with no incomplete primes. Thus the four stated points generate the entire
free rational group; torsion is trivial. Source and unedited receipt are
`basis-saturation.in/.txt`. The two original row points are basis vectors;
the other two independent directions are included.

## Exact finite computation

`search.cpp` enumerates all 121⁴ = 214,358,881 integer coefficient vectors in
the full basis box [−60,60]⁴. At 40 good primes it retains every point for which
the required cube condition is not ruled out. Points reducing to the identity
or to X=0 are retained, so a pole in the affine formula cannot cause a false
exclusion. Zero values of the candidate cube are also retained. The three
survivors are the identity and the two original row points. Exact rational
lifting independently recovers (51,72,115) and (162,165,178).

An unfiltered rational-arithmetic enumeration of the smaller complete box
[−2,2]⁴ (625 vectors) finds exactly those two cube rows and verifies that the
modular sieve preserves both. `verification.json` records the comparison and
the exact lifts of all larger-box survivors. This is a finite exclusion in
an explicitly complete group basis, not a classification of the infinite
group or of every completion of the two rows.

To reproduce locally:

    g++ -std=c++20 -O3 -Wall -Wextra -pedantic search.cpp -lgmpxx -lgmp -o search
    ./search 2 40 > search2.tsv 2> search2.log
    ./search 60 40 > search60.tsv 2> search60.log
    python verify.py

The separate `quotient-ranks.gp/.txt` explores reciprocal elliptic quotients
of the fixed genus-two factors. An elliptic rank less than the cubic field
degree by itself is insufficient to certify elliptic Chabauty here: the
trace-zero surface can contain both the original curve and the p-adic
Mordell–Weil closure. No rational-point completeness claim is made from those
exploratory rank computations.

**No new full cube-square witness, official Lean pass, submission or upstream
acceptance has been obtained.**
