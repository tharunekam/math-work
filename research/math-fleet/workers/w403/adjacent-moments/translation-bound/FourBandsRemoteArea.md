# More than six times the remote area in the four-band exclusion

Extend [FourSeparatedBands.md](FourSeparatedBands.md) to every positive width. Let w≥1 and R≥8w+8 be integers, take arbitrary subsets of the four integer intervals [kR,kR+w), k=1,2,3,4, and require that the first subset contains R and R+w−1. Add an otherwise arbitrary finite H⊆[5R,∞). These are actual positive bit exponents, not catalog indices. There is no parity, cardinality, height, spacing or run-count hypothesis on the ordinary set. Nor is there a restriction on the shape or number of runs of H.

**Theorem.** The resulting exceptional support T has W₃(T)≠W₁(S) for every ordinary support S whenever

    Σ_{e∈H} e ≤ (193/256) R² + R log₂(R)/16.

The inequality is inclusive. The previous theorem proved R²/8 for w≥9 with the same geometric hypotheses. This increases the quadratic allowance by 193/32=6.03125 before the extra logarithmic term. In particular adjacent pairs in the remote part, or several distinct remote clusters, cause no difficulty. The existing sign certificate is used with its original credit; this improvement is an area and factorial comparison. For the original registered predecessor and other credits see [the translation paper](UniformTranslationBound.md) (including @kamijyojapan, @RoaringRagnar, @jknollm and @YizhiJiao).

## The first ordinary block pays for much of the first exceptional block

Let A be the binary mask of the first exceptional block after removing 2^R. In a putative equality the first ordinary block is exactly the binary digits of P=3A, since P<2^R. When adding A and 2A, at most one input-one position of each maximal run is absent in P. To check this, let c be the incoming carry at the first position of the run. With two or more positions, the first two output bits are 1−c and c; the carry after the second is 1, and hence all subsequent input ones in that run produce a 1. A singleton loses at most its only position. Bits lost from distinct runs are separated by at least one zero in the input. Thus the set of lost positions has no two consecutive elements.

For any t nonadjacent positions of length w, their total physical exponent weight is at most t(R+w−t): take w−1,w−3,…,w−(2t−1). This upper bound is increasing through a=ceil(w/2). New bits in P can only reduce the net debit, so the sum of first exceptional exponents minus the sum of first ordinary exponents is at most

    a(R+w−a) ≤ (w+1)R/2 + w²/4.

The other three exceptional bands have combined area at most 9Rw+3w(w−1)/2. Therefore, after deducting the first ordinary word's area once, all four low bands cost at most

    (19/2)Rw + (7/4)w² + R/2 < 311R²/256.

The last strict inequality follows by substituting w≤R/8−1; the difference at that upper endpoint is (151/16)R−7/4>0. No ordinary bits at indices ≥2R have been used for this debit.

## The old certificate supplies an entire final interval of ordinary ones

For w≥9 the preceding 768-row joint sign and magnitude certificate, and for w≤8 the additional exact calculation below, say that, at a physical block k=2,3,4, the first negative unreduced ordinary digit is −b with 0<b<2^{kw+c_k}, where c₂=1, c₃=3, c₄=1. All earlier digits fit as integers, and H has no effect on this prefix. The actual digit is 2^R−b and therefore **every** relative position from s=kw+c_k through R−1 is one. The ordinary area of these t=R−s guaranteed marks is

    t[kR+(s+R−1)/2].

For k=2, s≤R/4−1, so both the guaranteed population and area obey

    t ≥ 3R/4+1,
    area ≥ (3R/4+1)(21R/8−1) > 63R²/32.

Here the last expression is obtained by decreasing the lower endpoint of the exact integer tail sum; its real polynomial extension is decreasing for s between 0 and R. For k=3, s≤3R/8, so the corresponding lower area is 295R²/128−5R/16. For k=4, s≤R/2, it is 19R²/8−R/4. Both higher bounds exceed (413/192)R² for R≥16. The forced area is disjoint from the first ordinary word in every case.

## Closing all eight small widths

For w≤8 put L=2^w and use A,B,C,D for the four binary masks as in the old paper. The first A is odd and contains its leading bit; 0≤B,C,D<L. Set P=3A. The next three residuals are

    d=12e₂(A)+3B−2e₂(P);
    e=e₀+3C,   e₀=60e₃(A)+12AB−6e₃(P)−6Ad;
    f=360e₄(A)+60e₂(A)B+12e₂(B)+12AC+3D
        −24e₄(P)−6e₂(P)d−2e₂(d)−6Ae.

Only use e and f after preceding residuals are nonnegative. From elementary-sum bounds, any such d<9L² and e<25L³, so these nonnegative words fit modulo 2^R. The direct enumeration considers all A,B and every C when d≥0, then checks the largest f at D=L−1. It independently records the largest negative magnitude in each applicable case (the most negative f occurs at D=0).

An independent integer program uses Newton power sums to compute the elementary coefficients and checks only the 21,846 admissible first/second-mask pairs. For fixed A,B with d≥0, the worst negative e is at C=0. If some C allows e≥0, its least such value is max(0,ceil(−e₀/3)). Over these applicable C,D, f has slope −6A in C and slope +3 in D. Test its maximum at that least C and D=L−1, and its minimum at C=L−1,D=0. This brackets all 1,145,324,616 complete four-mask configurations in widths 1 through 8. The two programs agree on the exact largest negative magnitudes:

|w|−d|−e|−f|
|---:|---:|---:|---:|
|1|4|0|0|
|2|0|198|0|
|3|92|198|4326|
|4|308|16398|0|
|5|1596|111126|0|
|6|6132|1069614|0|
|7|26044|8244054|0|
|8|103156|68676270|2017433798|

A zero is an empty negative case at that stage. Every starting configuration has a negative residual by stage four. Each displayed maximum satisfies exactly the same strict 2^{kw+c_k} bound used for larger w. All direct enumeration operations are exact integers; for masks <256 every term is smaller than 2^50 in absolute value, including the ordinary quadratic-in-d term. The separate endpoint program uses arbitrary-precision integers throughout.

## Absorbing the factorial with no bound on the ordinary order

Write n=|T| and m=|S|. The total number of tail marks is at most (ΣH)/(5R). Since R≥16, the elementary estimate log₂R≤R/4 (equality at 16 and a decreasing logarithm-to-argument ratio thereafter) and the hypotheses imply

    n+2 ≤ 4w+193R/1280+(log₂R)/80+2 ≤ 2R/3.

The net exceptional area after subtracting the first ordinary word, including H, is at most

    ((311+193)/256)R² + R log₂R/16
       = 63R²/32 + R log₂R/16.

The moment bounds W₃(T)<(n+2)!·2^{ΣT} and W₁(S)≥m!·2^{ΣS} use the complete and leading ordinary terms, respectively. In the critical quadratic case, m≥3R/4+1. The quotient m!/(n+2)! contains at least m−ceil(2R/3)≥R/12 factors each at least R/2 (ignore other factors). Its log is at least (R/12)log₂(R/2)≥(R/16)log₂R, since R≥16. Thus the ordinary factorial covers the entire logarithmic allowance, while its new area strictly exceeds the remaining 63R²/32. This excludes equality.

At k=3,4 we may discard the whole ordinary factorial. The outstanding exceptional total, including factorial, is bounded by

    63R²/32 + (1/16+2/3)R log₂R ≤ (413/192)R²,

below the already forced ordinary area. This finishes all cases.

The short additional checker checks all 131,071 nonempty binary masks of widths through 17, the lost-bit and physical-area bounds, and 8,955 exact endpoint comparisons over all integer R through 3000 starting at 16. The proof above gives the unbounded inequalities; the earlier sign certificate remains the input for w≥9, and the two exact additional checks supply the smaller widths. Neither this extension nor those arithmetic fixtures asserts a signed stock acceptance.
