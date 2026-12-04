# A finite affine-family crop obstruction at q = 32

Status: exact reproducible finite computation with a mathematical reduction. This
is not a Lean-checked theorem, an asymptotic obstruction, or a proof of Erdos 30.
It sharpens the q = 16 fixed-parent example in `crop-realization.md`: here the
strict gap survives optimization over every affine copy of the specified Singer
parent.

## 1. Parent, conventions, and the two optimization problems

Put q = 32, n = 33, v = 1057, r = 15, and k = n-r = 18. The canonical Singer
set is generated in F_(32^3) by the primitive binary polynomial encoded by 32771,
with a point admitted precisely when its relative trace to F_32 vanishes. It is

```
[1,2,4,8,16,32,55,64,110,128,139,220,256,278,299,339,
 349,440,453,512,529,556,598,678,698,703,755,793,880,906,
 925,991,1024]
```

The verifier independently checks the full multiplicative orbit in the binary
quotient, the trace construction, and that the 1056 ordered nonzero differences
represent every nonzero residue modulo 1057 exactly once. The affine family here
means exactly uD+t with gcd(u,1057)=1; no classification of other cyclic difference
sets is assumed.

A **source** is obtained by choosing a cyclic gap as the untouched outer gap,
rotating immediately after it, and representing the source as increasing integers

    0 = a_0 < a_1 < ... < a_32 < 1057.

Choose 15 pairwise nonadjacent deleted indices from {1,...,31}. Each deleted mark
merges its two incident source gaps; replace that merged gap by any positive
integer no larger than the merged gap. Every source gap not incident with a deleted
mark, including the chosen outer gap, stays unchanged. Read the 18 retained marks
after this compression as an increasing integer set B starting at zero.

For a given source, a consecutive target crop is the sequence of 18 marks
a_p,...,a_(p+17), up to integer translation, for 0 <= p <= 15. A cyclic crop of
18 marks has exactly 16 complementary outer cuts of this form. Translation t in
the affine family merely changes the starting point of the cyclic gap sequence,
so enumerating unit multipliers and all cyclic starts covers every affine source
and every admissible outer cut.

The first optimization minimizes the span of an arbitrary 18-mark cyclic crop.
The second minimizes that span among crops realizable by the preceding permitted
compression of the same source. The forced-pattern theorem and exact inequalities
in `crop-realization.md` give a direct test for the second optimization.

## 2. Exact results and exhaustive coverage

The results are:

| Quantity | Minimum |
| --- | ---: |
| Unrestricted 18-mark cyclic crop span | 339 |
| Realizable 18-mark consecutive crop span | 342 |
| Unrestricted 19-mark cyclic crop span | 366 |

All 900 units modulo 1057 were enumerated. Their sorted sets comprise 60 distinct
tuples, with exactly 15 units per tuple. Deduplication identifies only equal tuples,
not conjectured equivalence classes. For each tuple the verifier checks its perfect
differences, all 33 cyclic crop starts, and all 16 complementary outer cuts. This
gives 1980 crops and 31680 exact cut tests for the 18-mark problem. The 19-mark
minimum is checked independently over the same 1980 cyclic starts.

Precisely four distinct-parent crops have span below 342:

| Representative unit | Crop start in its sorted cyclic parent | Span |
| ---: | ---: | ---: |
| 5 | 0 | 339 |
| 11 | 0 | 341 |
| 353 | 15 | 341 |
| 165 | 15 | 339 |

For each of these four targets, the verifier additionally enumerates **every**
possible nonadjacent deletion pattern, without assuming the forced-pattern
theorem. If the deleted indices are T_0 < ... < T_14, the transformation
Y_i = T_i-i is a bijection onto the 15-element subsets of {1,...,17}.
There are therefore C(17,15) = 136 patterns. All four targets, all 16 cuts, and all
136 patterns yield 8704 checks of the original gap rules; none is feasible. This
second calculation uses only equality of untouched gaps and the upper bound on
each replaced merged gap.

The JSON output lists every unit group, its three individual minima, each rejected
short target, and a failed exact inequality for each of its 16 possible cuts.

## 3. Extension from consecutive crops to all own-parent subsets

Consider any permitted 15-puncture compression whose 18-mark output B is contained
in an integer translate of its own normalized affine source D_0. Suppose that
span(B) < 342. Translate B back into D_0. If B is not a consecutive block of D_0,
its convex hull contains at least 19 marks of D_0. The first 19 of those marks
would form a cyclic 19-mark crop with span at most span(B) < 342. This contradicts
the independently verified lower bound 366.

Thus B would have to be a consecutive crop. Every possible such crop and its
complementary outer cuts has already been checked, and none of span below 342
is realizable. Consequently:

> Every permitted 15-puncture compression of an affine copy of this q = 32 Singer
> set, whose 18-mark output is contained in an integer translate of its own
> normalized source parent, has span at least 342.

The original unrestricted optimum is 339, so the additional realization rules
produce a strict global gap even after all unit multipliers and translations are
allowed.

This assertion concerns containment in the same normalized source parent. It does
not prohibit an output escaping that parent, nor an output which happens to lie
in some different affine parent. The asymptotic rigidity theorem supplies the
same-parent conclusion only in its stated quantitative range; it is not being
invoked numerically at q = 32 and r = 15.

## 4. Attaining the realizable bound

A witness uses unit 19, crop start 29 in the sorted cyclic parent, and split p = 1.
The normalized source begins at cyclic index 28:

```
[0,24,36,42,45,67,86,124,147,199,200,207,246,263,317,337,
 350,352,366,444,478,575,586,626,652,656,684,711,721,840,
 908,913,1009]
```

Delete indices

```
[1,5,7,9,11,13,15,17,19,21,23,25,27,29,31].
```

The resulting compressed positions are

```
[0,12,18,21,43,62,100,123,175,176,183,222,239,293,313,
 326,328,342].
```

These are source indices 1 through 18 translated by -24. The verifier checks all
original compression inequalities directly and independently checks that all 153
positive pairwise differences of the output are distinct. Its unchanged outer
gap has length 48, so this witness has compressed circumference 390. No claim that
390 minimizes circumference is needed or made here; the certified optimum is the
integer span 342.

## 5. Reproduction and limits

Run `python verify_singer1057_crop_gap.py` from a location where its two sibling
modules are available. The standard library is sufficient. The receipt records
the exact command, Python version, source hashes, stdout hash, empty stderr, and
exit status zero. There are no floating-point calculations in this verifier.

The result supplies finite evidence that the realization inequalities carry
information beyond unrestricted cropping. It gives no uniform growth bound in q
or r, does not exclude general nonuniform compression, and does not settle the
uniform repair criterion or either half of Erdos 30.
