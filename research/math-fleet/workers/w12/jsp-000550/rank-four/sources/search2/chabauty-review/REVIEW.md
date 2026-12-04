# Independent review of rational directions in the saturation of two points

Let (P=P_{18}), (Q=P_6), (2H=P+Q), and let (A) range over
the saturation of (ℤP+ℤH) in the degree-six curve's
Mordell–Weil group. The only (A) whose direction is rational in
(ℙ^1) are (P,-P,Q,-Q). Their directions are (18/17)
and (6). The first direction forces (3F(18g)-4F(17g)
=-28g(g^2-1)(383g^2-2)), with (F(X)=X(X^2-1)(X^2-4)), so its sole
positive integer scale is (g=1) and the two length-five intervals
overlap. The second direction exceeds ((4/3)^{1/5}). Further
independent Mordell–Weil points exist outside this saturation, so
the subgroup theorem leaves the full (4/3) case open.

## Logarithms and their common coefficients

There are six distinct roots of the monic degree-six field polynomial
modulo (p=449). Hensel lifting gives six field embeddings into the
same (ℚ_p). We checked each embedding's canonical curve
coefficients and direction function (T=27t=η+D/x) modulo (p^4)
from the original formulas. The cubic discriminant and (D) are
units in all six places. The elliptic origin maps to (η);
over (x=0) the coordinate (1/T=x/(η x+D)) is regular.

Write (N_i=#E_i(𝔽_p)). Each (N_i) is prime to (p).
The formal logarithm with parameter (z=-x/y) begins with (z).
In degree (k≥2) the denominator divides (k), and for (h≥1)
one has (kh-v_p(k)≥2h). Thus the logarithm preserves depth and
leading digit on the kernel of reduction. The normalized homomorphism
(ℓᵢ(A)=log([N_i]A)/(pN_i)) is integral. If
(kA=uP+vH) with (k>0), additivity gives the same coefficients
(m=u/k,n=v/k) for all six embeddings, including when (A) has a
torsion translate. The matrix of the first two logarithm rows has
determinant (276 mod 449). Its inverse is integral, so (m,n)
are in (ℤ_{449}), even when (449 divides  k).

## Independent finite calculation

The GP script regenerated the frozen 103 KB local transcript
byte-for-byte. Both upstream standard-library replays passed against
their saved outputs. Our checker uses elliptic addition by chords
to recompute all normalized logarithms independently. For a lift
(B=(x,y)) with (y) a unit, let (d) denote its reduced point's
order. All additions before ((d-1)B) use a unit denominator,
including the initial doubling. At the last addition its chord
slope has reciprocal
(s=(x((d-1)B)-x)/(y((d-1)B)-y)∈ pℤ_p). The chord
addition formulas give (z(dB) ≡  s mod  p^2), also when (s=0)
and (dB=O). Since (d divides  N_i), the normalized logarithm digit
is (s/(pd) mod  p). This computation uses ordinary integer
arithmetic modulo (p^2). An exact two-torsion lift and the origin
each have zero logarithm. We checked (2H=P+Q) on the original
coordinates modulo (p^4), as well as the directions of (P,Q).

| Check | Result |
|---|---:|
| Points across all six smooth projective reductions | 2,772 |
| Common projective direction reductions | 19 |
| Cartesian product tuples across those reductions | 1,156 |
| Compatible tuples modulo (449^2) | 8 |
| Branch tuples ruled out modulo (449^3) | 4 |
| Tuples of signed control points remaining | 4 |

Every finite residue point, each (x=0) disk and the elliptic
origin were included before intersecting directions. Translation on
the smooth model gives, in each target chart, the first variation
(s(dT/ω)), or (s(d(1/T)/ω)). The derivatives are
(-2yD/x^2) and (2yD/(η x+D)^2), respectively. Replacing the
translation's leading digit by the difference of normalized
logarithms gives an affine-linear condition on (m,n). We matched
every resulting row before independently intersecting them with
two-by-two determinants. Each consistent tuple has a unit minor.
The intersection includes all projective rational directions, even
those with denominator divisible by 449.

The four branch candidates have (T ≡ 92). We independently lifted
their three simple cubic roots by Newton iteration to modulus (p^4).
Their direction values there all equal the direction at the origin of
the third embedding. Equality to this finite precision already
suffices. The invariant differential gives (y=f'(e)s+O(s^2)) and
(x=e+f'(e)s^2+O(s^3)) around each affine two-torsion point.
At the origin (1/x=s^2+O(s^3)). The resulting quadratic leading
coefficients across the four places are (104,263,62,426). For the
four admitted pairs of (m,n mod 449) their second digits disagree,
as recorded in the receipt.

## From finite data to uniqueness

Compare any remaining putative point with the signed control having
the same six residue points. The common logarithm coefficient
differences (a,b) lie in (pℤ_p). If either is nonzero,
take (h=min(v_p(a),v_p(b))). At every embedding the difference
point is in the kernel of reduction and its formal parameter has
valuation at least (h+1), with leading normalized digit
((a/p^h)ℓᵢ(P)+(b/p^h)ℓᵢ(H) mod  p). Since both compared
directions are rational and finite on these four tuples, their
difference is the same rational number in each embedding.
First variation at depth (h+1) gives the homogeneous system
with the same row-difference matrix already checked to have rank
two. It forces (a/p^h,b/p^h) both to vanish modulo (p), a
contradiction. If (a=b=0), the difference has zero formal
logarithm inside the kernel of reduction, so the two points agree.
This establishes exact uniqueness at arbitrary depth, including
torsion translates in the saturation.

## Reproduction

From this directory, with the frozen source directory in its original
relative location, run

    python3 chord_replay.py | cmp - chord_replay.json

The producer's complete GP and Python commands are in
`../../c/chabauty43/CHABAUTY43.md`. The independent script pins the
producer manifest digest and emits exact finite counts and digits.
