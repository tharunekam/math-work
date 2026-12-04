# Free-intercept quadratic controls and complete chord complements

Starting from the 210 archived models in `single-fiber-catalog.json`, exact
interpolation tested all 3,840 signed triples through `(0,1)` and all 816
signed quadruples with the first ordinate positive and free intercept. None
of the triples admits a quadratic of nonzero curvature with intercept 1;
nine of the quadruples admit a quadratic with unrestricted intercept. The
input models came from `elliptic-search/seed-71-r6.json` and the previously
computed `elliptic-search/new-highrank-cf80/` receipts; all 210 coordinate
lists are included in this packet. `replay.py` verifies every input by direct
substitution and reproduces all nine exact quadratics. These are existing
integer points, not newly discovered MO511399 witnesses.

For example, with `F=(1+x)(1+2x)(1+53x)`, the polynomial `49-30x-x^2`
intersects the two branches of `y^2=F` at the four positive inputs
`1,8,12,25`. Two quadratics on the model `(1,55,276)` have the five distinct
positive inputs `4,8,17,89,4870844` between them.

## A finite enumeration with no upper cutoff on the larger input

Write `F=1+A x+B x²+C x³` with positive integer coefficients and fix a
rational point `R=(h,k)`. For a nonvertical line of slope `m` through R,
write `t,u` for the abscissas of its two remaining intersections, counted
with multiplicity. Comparing coefficients after shifting x by h gives

```
m² = C(t+u+h)+B
C(t-h)(u-h) = F'(h)-2km.
```

If `1≤t≤u`, choose a positive integer `N` such that

```
N ≥ 2|h|+2,  C N² ≥ 8|F'(h)|,  C N ≥ B,  C N³ > 1024 k².
```

It follows that `t<N`: otherwise both distances from h are at least half
their respective abscissas, and
`|F'(h)-C(t-h)(u-h)| ≥ C t u/8`. The first identity gives
`m²≤4Cu`. Squaring the second yields `C t² u ≤ 1024 k²`, contradicting
the final bound. For every candidate `t<N` with `F(t)` a square the program
uses both signs to recover the slope to R, or the tangent if that point is R,
and recovers u from the first identity. A vertical line cannot have two
distinct finite remaining abscissas. There is no independent cutoff on u.

If four marked points lie on a quadratic, their group sum is zero, by the
divisor of `y-Q(x)` (the pole at infinity has order four). For a fixed pair
of signed marks, the chord through the complementary two consequently has
a fixed third intersection, up to the harmless overall ordinate sign. The
code computes its x-coordinate from the original pair's chord and checks
the known complementary pair is recovered in every case.

For the 9 four-mark controls, all 54 choices of two shared marks finished.
The smallest-mark exclusive bounds range from 11 to 2,310. In 50 designated
cases the only unordered distinct positive pairs were the original and its
known complement; four had three pairs. The only two records with more than
one complement disjoint from the shared marks describe the same model,
shared pair `(8,89)`, and anchor abscissa `779/46`. Its complements are
`(4,17)` and `(17,4870844)`: they overlap at 17, giving five marks in all.

This rules out a sixth mark by joining two complementary pairs at these
specific signed anchors, even with unequal curvatures. It is not a
classification of all integral points on a curve. Run `python replay.py`
and `python complement.py` from this directory; both require only the Python
standard library. `complement-results.json` is the exact arithmetic receipt.
