# Frequent slopes and a rational-distance grid in the remaining frame

Normalize the single 24-ray class of diameter-squared-distance-field.md. A point can be written uniquely up to its signed rational scalar as

    z = t (1+i)^a ((3+i√3)/2)^b,          t∈Q, 0≤a<4, 0≤b<6, t≠0.

The two generator angles are 45° and 30°, and their squared norms are 2 and 3. The 24 pairs (a,b) give the twelve unoriented 15° lines and the two allowed radial types on each. In fact a ray index j satisfies j≡3a+2b mod 12 and the squared radius has squareclass 2^a 3^b. The two solutions for the same line differ by (2,3) and hence by squareclass 3. Every coordinate belongs to Q(√3).

Two noncentral sites have rational squared separation exactly when their a-values agree or their b-values agree. To verify this directly, write their quotient as qv, where q is in Q(i) and v is in Q(i√3). Write q=A+iB and v=C+i√3D, with all four letters rational. Their product has real part AC−√3 BD, rational precisely if B=0 or D=0. The rationality of the squared distance is equivalent to rationality of this real part because the two norms squared are rational. B=0 exactly when the first generator exponents agree mod 4, and D=0 exactly when the second exponents agree mod 6. Thus a common column is contained in a similarity of Q(i) and a common row in a similarity of Q(i√3); every cell is contained in a single physical line. This grid describes all rational *distance values*, regardless of the individual rational scalars.

For a nonrational squared distance ξ+c√3 write f=ξ/|c|, and scale both site squared radii by |c|, giving x,y in Q. For a scalar angular trace ±√g, g=1,2,3,4, the sum x+y=f and the product xy=3/g. For a primitive 24th-root angle the trace is (±√6±√2)/2. When the rational radical component has magnitude |c|, the product is 2 and x+y=f±1. When it has magnitude 3|c| the product is 6 and x+y=f±3.

As in the decagonal proof, a frequent nonrational length must have one radius shared between two distinct products, since all disjoint radial pairs together contribute at most n edges. For rows (H,s),(J,t), shared radius x=(H−J)/(s−t)>0 forces f=x+H/x−s. All seven possible slopes are

    37/20, 2, 61/28, 34/15, 5/2, 7/2, 4.

The following table contains every possible larger-to-smaller **squared radius ratio** of a frequent nonrational length. For each f, solve x+y=f+s and xy=H in positive rationals; the ratio is x²/H with x the larger root. A nonsquare rational discriminant eliminates both values.

| H | s | squared radius ratios ≥1 |
|---:|---:|---|
| 3 | 0 | 4/3, 3 |
| 3/2 | 0 | 3/2, 6 |
| 1 | 0 | 1, 25/9, 4 |
| 3/4 | 0 | 25/12, 3, 49/12 |
| 2 | −1 | 2 |
| 2 | 1 | 32/25, 2, 8 |
| 6 | −3 | none |
| 6 | 3 | 3/2, 96/49, 54/25, 8/3, 6 |

In particular, two sites in different rows and different columns with squared radius ratio larger than eight always give a rare distance. More generally any ratio absent from its own row in this table does so. For each such distance the graph has maximum degree two: if the data had a shared radius across two products, its slope would be in the seven-value list and the actual rational roots would pass that row. For an at-most-one-rare configuration all such edges must share the sole rare value and every site has at most two such neighbors. This combines an unrestricted rational-amplitude description with a finite pair test. The higher-order incidence geometry of a one-rare counterexample in this frame remains unresolved.

Exact implementation: ShellFrequency.lean, including the rational-root transfer and the two finite tables. The independent Fraction calculation produced the seven slopes by pairwise subtraction followed by integer numerator and denominator square tests. These conditions are necessary, without a claim that each listed ratio produces a frequent distance.
