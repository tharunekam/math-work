# Why the integral star proof needs no field extension

The complex eight-case theorem identifies B=ζ^j and Q=ζ^k for the *standard* ζ=exp(2πi/30). In each nonmirror row, if B and Q come from units in an integral coefficient ring, then so does ζ itself. The integer identity in the table is ja+kb+15c=1+30d. Thus the unit B^a Q^b (−1)^c specializes to ζ. All exponents on the coefficient-ring units are nonnegative.

|j|k|phase|a|b|c|d|
|---:|---:|---:|---:|---:|---:|---:|
| -4 | 2 | 25 | 4 | 1 | 1 | 0 |
| -4 | 3 | 27 | 2 | 3 | 0 | 0 |
| -3 | 4 | 3 | 1 | 1 | 0 | 0 |
| -2 | 4 | 5 | 0 | 4 | 1 | 1 |
| 2 | -4 | 25 | 1 | 4 | 1 | 0 |
| 3 | -4 | 27 | 3 | 2 | 0 | 0 |
| 4 | -3 | 3 | 1 | 1 | 0 | 0 |
| 4 | -2 | 5 | 4 | 0 | 1 | 1 |

If no unit specializes to the standard root, every physical pure comparison is a literal mirror. In any characteristic-three reduction the three mirror constraints are incompatible with distinct nonzero old residues, by characteristic 5 or 7 elimination. If such a lifted root exists, its reduction w has x=−w satisfying Φ₅(x)=0 and x≠1. The arbitrary-residue-field 80-element chart then applies. No prime has to be extended to another number field, and no injectivity of the reduction map is assumed.

The formal endpoint is `Erdos132.ThreePrimeBalance.no_integral_star` in `ThreePrimeIntrinsicStar.lean`. It has the original coefficient ring, injective complex embedding, characteristic-three reduction, old units r,s whose residues and 1 are distinct, and three possible continuations with the actual norm/phase hypotheses on each comparison that remains nonzero after reduction. The exact native grade is collected by `.github/workflows/w50-mann-cyclotomic.yml`.
