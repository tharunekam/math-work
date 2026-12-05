# Finite classification of the cubic Bose patterns {0,1,4,b}, 13≤b≤39

For each b in this range the four ordinary integers form a B3 set: b>3·4 separates sums using different numbers of copies of b, and the same separation works for the earlier 4 and 1. Consider a *homothetic copy* a+d{0,1,4,b} of four distinct residues in a cubic Bose–Chowla cloud. The step d can be any residue. The following table gives exactly the characteristics where some finite field and some step realize that copy.

| Fourth exponent b | Permitted characteristics |
|---:|---|
| 13 | 3 |
| 16 | 2 |
| 21 | 11 |
| 23 | 13 |
| 29 | 19 |
| 33 | 17 |
| 34 | 7 |
| 35 | 1889 |
| 36 | 37 |
| 37 | 5, 19 |

The remaining 17 exponents admit no four-distinct-residue copy at any step over any base field: 14, 15, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 30, 31, 32, 38, 39. In particular, one shape in this range, b=35, first becomes available in the exceptional characteristic 1889. These are finite-template existence claims. AnchoredBoseThreading.md treats the different requirement that a normalized prefix recur over unbounded fields.

## Exhaustive elimination

As in FourPointCloudObstruction.md, the existence of a homothetic copy is equivalent to four distinct powers 1,x,x⁴,x^b belonging to a single base-field affine line avoiding zero, with x of degree three. In one direction take x=g^d. Conversely, multiply the line through 1 and x by (x−1)^(-1) and then take logarithms in any primitive base. This produces the required translate and step. With t=x³+x²+x in the base field, the monic cubic X³+X²+X−t is irreducible. Reducing R_b(X)=(X^b−1)/(X−1) in that cubic basis gives A_b(t)+B_b(t)x+C_b(t)x². Thus B_b(t)=C_b(t)=0.

Neither t=0 nor t=−1 can support the irreducible cubic: the former gives root 0 and the latter root −1. Divide out every monic shared factor T or T+1 from B_b,C_b over the integers. For all 27 cases the remaining integer resultant is nonzero. Every characteristic supporting a simultaneous root must therefore divide this integer. The checker factors that resultant, reduces both polynomials modulo every candidate prime p, takes their gcd and factors it into irreducible polynomials h(T) over F_p.

For each h, substitute f(X)=X³+X²+X and form h(f(X)) in F_p[X]. If t has minimal polynomial h, a cubic root x over F_p(t) exists with full relative degree three exactly when this composition is irreducible: t=f(x) gives the intermediate field, and the required total degree is 3·deg h. If the defining cubic already has a factor over F_p(t), every larger base field containing that t still has the factor. When the composition is irreducible, testing the six powers differences X^i−X^j modulo it is necessary and sufficient for four distinct residues; the base field can be chosen to be F_p(t). Then x has degree three, and the line through 1,x avoids zero. When the two polynomial coefficients vanish identically modulo p, a single concrete irreducible h with the required properties suffices to establish feasibility; each such case in this calculation found an explicit h.

Run `python classify_four_point_clouds.py` with SymPy. The receipt in receipts/four-point-finite-classification.json gives every candidate prime and each accepted characteristic with a monic h, recording polynomial coefficients from highest degree to constant. Where both coefficients vanish identically in that characteristic, it records a single successful h. This calculation classifies ordinary homothetic copies in an unscaled cloud; after a nonunit image of an entire cloud, extra congruences can arise.
