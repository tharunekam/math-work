# Both orientations of a congruent midpoint pair protect signed translation circles through 6.94485 log n

For all but O(N^0.999993) moduli n∈[N,2N], at most O(n^0.999993) members of each signed translation circle {Tᵏ} and {−Tᵏ} are within original radius floor(6.94485 log n). Thus almost every level, both among the integers and relative to the primes, has original signed diameter ≥6.94485 log n up to rounding. At cutoff 6.90 the identical proof gives both exceptional exponent and circle-hit exponent **0.94297**. At 6.94 it gives **0.99383**. All thirteen certified cutoffs and exponents are in borel-census/symmetric-line-cusp-pressure.json. This is a density-one result; the general all-modulus bound is in midpoint-cusp-fibres.md.

## Congruent rows and their common integer line

Use the integral normal form and midpoint reduction in average-rational-line-midpoint-cusps.md. With m=ceil(c log(2N)/2)+2, consider two primitive integral rows x,y of signed halfwords of length ≤m. They coincide modulo n, allowing a central sign on a halfword for the second circle. Integral equality gives O(m) pure translation hits per modulus. For each distinct pair choose x to be the larger row. Bin its size ≍X, the other size ≍Y, the size of the primitive direction z of x−y as ≍Z, and the absolute determinant |det(x,z)|=|det(y,z)| as ≍T. Signs and coordinate octants cost constant factors. All bins are dyadic. The nonzero scalar in x−y=qz is divisible by n and contributes N^o(1) possible n. A primitive row has O(m) determinant-one completions of marked length ≤m. It suffices to count triples (x,y,z) up to N^o(1) factors.

We have X≫N and Z≪X/N. Bounded continued-fraction digits of a marked row give |det(x,h)|≫X/((m+1)||h||) whenever 0<||h||≪X and h is not parallel to x. The argument uses consecutive convergents as in the previous proof. At the cutoffs here X≪α^m<N^1.05, so Z≪N^0.05. A parallel z is impossible: primitive y would equal ±x, with x≠y and n>2. Hence T≫X/((m+1)Z)≫N/(m+1). Since T≪YZ, we have XY≫N²/(m+1), Y>N^0.94 and T≪XY/N.

For a fixed x, the possible small directions are at most O((m+1)TZ/X). Indeed the values det(x,z) lie in an interval of total width O(T) and distinct values have separation ≫X/((m+1)Z), by the same continued-fraction bound on the nonzero difference of two directions. Equal values force a parallel difference too short to be a nonzero multiple of the primitive x. The lower bound on T absorbs the endpoint term. When y is fixed the symmetric estimate is O((m+1)TZ/Y); one still has Z≪Y. This count pays for actual directions at the specified determinant, rather than for an entire disk of radius Z.

Once the full x and z are fixed, admissible partners on the line det(y,z)=det(x,z) are spaced in angle: two distinct ones differ by an integral multiple of z, so their determinant is an integer multiple of |det(x,z)|≥constant·T. Within any angular interval of width O(T/Y²), this allows at most O(1) line points of size ≍Y. The same statement with X and Y exchanged holds after fixing y and z.

## Counting prefixes and suffixes in both orientations

For a row of size W∈{X,Y}, split its positive continued-fraction run word after its denominator first crosses W/√T. The crossing size is between a constant times W/√T and O((m+1)W/√T), and every completion of that prefix lies in an angular interval of width O(T/W²). The continuant prefix norm is ≫W/√T, and the remaining suffix norm is ≫√T/(m+1). Both crossovers grow by fixed powers of N here. As detailed for the previous certificate, signed orientations, determinant parity, and endpoint ambiguities contribute a bounded factor or O(1) cost. The summed positive run cost is at most m+O(1). If the prefix cost is p_W, the suffix cost is at most m−p_W+O(1). We also split the counting into those O(m²) prefix-cost pairs.

Let P_x,P_y and S_x,S_y be upper bounds for the numbers of admissible prefix and suffix strings for the corresponding scales/costs. Counting one endpoint in full and using only the separated angular cells for the other gives both bounds

    (#triples) ≪ N^o(1) (TZ/X) P_x S_x P_y,
    (#triples) ≪ N^o(1) (TZ/Y) P_y S_y P_x.

By the smaller being at most the geometric mean, we obtain

    (#triples) ≪ N^o(1) (TZ/√(XY)) P_x P_y √(S_x S_y).

This joint use of the two costs is needed: an unusually expensive prefix can only occur with a comparatively short suffix at the same endpoint.

For real γ between consecutive nonnegative integer moment degrees i,i+1, Hölder interpolation bounds the total norm moment up to cost p by O(exp(β_γ p)), where β_γ is the linear interpolation of the two certified log-pressure upper bounds. The integral positive-run moment includes every prefix and suffix here: a final digit-swap J is orthogonal and exchanges the odd-determinant word with a determinant-one positive run matrix with the same norm. Its marked length is ≤p+O(1) and the run string is recoverable up to fixed endpoints.

Use prefix degrees θ_x=8, θ_y=7 and suffix degrees η_x=17.2918, η_y=15.3480. For B_x=2.68458800 and B_y=2.40117620 the exact positive rational transfer matrices verify β_{θ_i}≤B_i and β_{η_i}≤2B_i for i=x,y. Multiplying the prefix count by the square root of its suffix count at each endpoint now gives

    P_i √S_i ≪ N^o(1) exp(B_i m) (W_i/√T)^(−θ_i) (√T)^(−η_i/2).

There is no dependence on the particular prefix cost in this bound. Define u=1+(θ_x+θ_y)/2−(η_x+η_y)/4>0. Apart from the pressure and subpower factors, the triple count is then

    Z T^u X^(−θ_x−1/2) Y^(−θ_y−1/2).

Using Z≪X/N, T≪XY/N and θ_x−θ_y=1, this is bounded by

    O(N^(−1−u) (XY)^(u−θ_y−1/2))
      ≤ N^(−(θ_x+θ_y)/2−(η_x+η_y)/4+o(1)).

Here u−θ_y−1/2<0 and XY≫N²/(m+1). The difference of one between the prefix degrees cancels the unequal sizes of the two rows.

## Consequences for the original spheres

The total nonpure marked-circle hit count across N≤n≤2N is bounded by N^(E(c)+o(1)), with

    E(c) = (c/2)(B_x+B_y) − (θ_x+θ_y)/2 − (η_x+η_y)/4.

At 6.94485 this is ≤1.999984752185 and at 6.90 it is ≤1.88593649. Counting moduli having more than N^a hits gives O(N^a) exceptional n whenever 2a>E(c) and a>1/2. The original O(Nm) pure hits are harmless. The accompanying plain Node script independently verifies the six integer polynomial-moment contractions, the rational logarithm majorants, both interpolated suffix budgets and every strict exponent in the table.

The individual original signed rank at floor(6.9 log n) has at least n^(1.0215−o(1)) elements on the good 6.94485 levels. Indeed, translating the n−o(n) missed circle elements by a short integral ball of radius (6.94485−6.9)log n−O(1) gives that many exterior elements, via its ≫φʳ/(r+1) distinct primitive first columns. The original signed lower boundary bound and injective integral subball then apply as in average-rational-line-midpoint-cusps.md. This lower bound is a statement about one actual sphere; consecutive order at the middle ranks remains open.
