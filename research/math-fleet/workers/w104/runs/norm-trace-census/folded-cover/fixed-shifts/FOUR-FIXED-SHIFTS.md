# All half-degrees for four fixed negative Frobenius powers

Let q=2^m, m≥1. On GF(q²), let d be the unique normalized exponent which is 1 modulo q+1 and −2^k modulo q−1. The following lists are exact; every other m for the indicated k has differential uniformity at least six. Taking the compositional inverse preserves the entire classification.

| k | ground exponent | half-degrees m with uniformity four |
|---:|---:|---|
| 1 | −2 | 1, 3, 5 |
| 2 | −4 | 1, 2, 3 |
| 3 | −8 | 1, 3 |
| 4 | −16 | 1, 2, 3, 4, 5 |

For odd m use the folded cover of ../FOLDED-COVER.md with D=2^k and C=1 over GF(2). On GF(2^m) this C has binary trace one. The same divisor and differential calculations hold for every D≥2, with cover degree d₀=2D²+12D+2 and genus D−1. Above a finite nonzero A one again has a separated ordered triple exactly when the three displayed involution classes give six original inputs at the chosen target.

For the specialization A=1, the t-coordinate norm polynomial factors over GF(2) into the following degree patterns. Each entry j×b denotes b different irreducibles of degree j. The polynomial replay recomputes every entry. Twice the lcm of these degrees splits all coordinate pairs, so every geometric triple component is fixed over that field.

| k | d₀ | factor degrees and counts | odd prime extension containing a separated triple | first odd m covered by Hasse–Weil |
|---:|---:|---|---:|---:|
| 1 | 34 | 9×2, 16×1 | 13 | 35 |
| 2 | 82 | 9×2, 20×1, 22×2 | 13 | 43 |
| 3 | 226 | 12×1, 29×2, 30×3, 66×1 | 13 | 53 |
| 4 | 706 | 4×1, 10×1, 52×1, 133×2, 187×2 | 23 | 61 |

The prime in each row is coprime to the stated splitting degree. The triple through the exhibited rational point therefore lies on a component defined over GF(2). Over GF(2^m) the lower bound is 2^m+1−2g₃·2^(m/2)−2d₀³ with the same compositum bound g₃ as in the first cover proof. For k=1,2,3,4 the upper bounds on g₃ are 78,609, 1,143,081, 24,005,721 and 724,725,945. These numbers give the four listed cutoffs. For all odd m down to 13 below the cutoff, coordinates in finite-points.json reconstruct at least six actual inputs. In the seven small half-degrees 1,3,4,5,7,9,11 the complete direct spectrum maximum is independently computed by enumerating every original input at increment one. Homogeneity of the monomial treats every nonzero increment. These exact counts establish the positive endpoints as well.

For even m and odd k the nontrivial norm kernel contains the third roots of unity and forces uniformity at least ten. For k=2, the even case was already classified in ../FOLDED-COVER.md. For k=4 that same work covers m≡2 mod 4, and 8|m gives the norm-kernel obstruction. The remaining half-degrees are m=4p with p odd. Work over GF(16)=GF(2)[v]/(v⁴+v+1), with C=v³, which has absolute trace one. Set A=C. The t-norm is irreducible of degree 706 over GF(16), as the exact Frobenius gcd calculation shows. All points above this value split over an extension of degree 1412. At p=3 the m=12 packet exhibits a rational separated triple, and 3 and 1412 are coprime. This gives a component over GF(16). The Hasse–Weil bound is now positive for every odd p≥17. The exhibited original inputs cover p=3,5,7,9,11,13,15 and the complete m=4 spectrum gives four.

The coefficient encodings in the data are binary polynomial basis words in K, followed by the exterior quadratic U²+U=C for the physical coordinates. The independently checked derivative in L is exactly x↦(x+1)^d+x^d. The search reconstructs t only when the remainder after eliminating X is linear with nonzero leading coefficient; every accepted witness is checked directly and the exhaustive small positive cases use the complete spectrum.

Run `node check.mjs` for the cover degree factorizations, finite points and the exact small field computations. To reproduce a specialization search, run `node write-pencil.mjs k a low C pencil.txt` (coefficient field of binary degree a and polynomial low word low), compile general.cpp with the x86 carryless-multiplication option, and invoke the executable on the pencil path, ground binary degree m, the low word of its irreducible polynomial, first target and optional target count. For example the m=44 case uses `node write-pencil.mjs 4 4 3 8 pencil.txt` followed by `./search pencil.txt 44 33 738123691 1`. The mathematical results here have exact finite arithmetic certificates and a written curve proof.
