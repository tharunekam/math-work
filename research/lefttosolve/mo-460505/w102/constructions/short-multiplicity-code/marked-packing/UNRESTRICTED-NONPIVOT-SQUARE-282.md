# Nonpivot weight-square sum at most 282

**Theorem.** In the full regular ternary projective model for MO 460505, fix any short direction p of weight 12. Then the weights on the other short directions satisfy

```
sum over x unequal to p of w(x)^2 <= 282.
```

Equivalently, the sum over all short directions, including this pivot, is at most 426. The conclusion holds for every choice of weight-twelve pivot in any regular realization. It leaves the original existence question open.

## Reduction to five histograms

The projective points have selected-vector-plane degrees 1+3w(x). There are 109 selected planes. For every hyperplane H, summing these degrees over its 364 points gives W(H)=24+3p(H), where p(H) counts the selected planes contained in H. The total weight is 108, so the nonpivot weights sum to 96. In particular their square sum is even.

The completed square-286 obstruction gives the upper bound 284 on the nonpivot sum. At 284, the exact rational four-mark plane-and-pair packing calculation leaves precisely the five multiplicity histograms listed below. An entry gives the numbers of nonpivot marks of weights 1, 2, 3 and 4, in that order. The preceding bound and the finite class-cut certificate are immutable. [Upper bound 284](https://github.com/tharunekam/math-work/commit/efdd50c6cfba10d7411235d7c38b1da3a0686623) · [Exact square-284 class cuts](https://github.com/tharunekam/math-work/commit/f2979ac1b7b1358da4152bf451b575a04e361c46)

| Histogram | Obstruction |
|---|---|
| (1,1,31,0) | The signed covariance identity makes its lone positive and negative projective columns coincide. |
| (7,7,17,6) | The six-maximum star calculation exhausts the pivot and marking alternatives. [Proof and finite receipts](https://github.com/tharunekam/math-work/commit/41ab9a27c14c76966494d6751fe9c2912e6041a2) |
| (8,4,20,5) | The 22 remaining physical five-maximum, eight-light cores have 752 admissible pivots. Every possible choice fails to support the forty necessary single-maximum planes. [Complete eight-light proof](edge-284-eight-lights/star-cover/COMPLETE-EIGHT-LIGHT-OBSTRUCTION.md) |
| (9,1,23,4) | Of 1,008 weighted hyperplane possibilities, 1,006 violate a compulsory incidence. The two remaining hyperplanes admit no exterior matching. A separate Witt-space enumeration reproduces the initial restrictions. [Complete proof](https://github.com/tharunekam/math-work/commit/972f191bacc196606311121909318bdd03f7c65d) · [Independent Witt enumeration](https://github.com/tharunekam/math-work/commit/8ff32843869fc2463103e72520d252bf3782b7b8) |
| (11,1,21,5) | Two independent finite calculations exclude the five-maximum, eleven-light endpoint. [Proof and receipts](https://github.com/tharunekam/math-work/commit/487727639c875e110dddce84c332f101e75cc04f) |

For the first row, every linear functional f satisfies Σw(x)f(x)²=0 in F₃ by the hyperplane and total-weight congruences. Polarizing gives Σw(x)xxᵀ=0. Weights 3 and 12 vanish in this identity. If a represents the one weight-one mark and b the one weight-two mark, the equality is aaᵀ=bbᵀ. For a nonzero column v, the image of vvᵀ is exactly its one-dimensional span. The equality therefore identifies the projective rays of a and b, which have different weights. This contradicts the histogram.

Exhausting all five rows removes 284. Since the nonpivot square sum is an even integer and was already at most 284, it is at most 282.

## Scope at the new endpoint

The bound does not assert that 282 is attained. The separate square-282 investigation gives exact class cuts and further structural conditions on its surviving histograms. [Square-282 catalogue](https://github.com/tharunekam/math-work/commit/1f186090b840c84f594788c059a067984ee4bee8)
