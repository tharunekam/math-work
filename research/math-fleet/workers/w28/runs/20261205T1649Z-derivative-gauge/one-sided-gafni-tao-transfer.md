# A one-sided derivative controls at least one third of the opposite slope

Let F denote the Euler totient-ratio distribution function. At any interior x with finite strictly positive right derivative d,

    liminf_{h↓0} (F(x)−F(x−h))/h ≥ 0.340658204851630 d.

More generally, with Y=−log X, if the law of Y has finite positive left derivative L at y, then every bounded nondegenerate interval I satisfies

    liminf_{H→∞} H Pr(Y∈y+I/H) ≥ 0.340658204851630 L |I|.

The signed interval may lie entirely on the side where differentiability is unknown.

## Residual law with one-sided data

Set α=30/43, κ=40/59, c=15/28, j=20/39. The largest actual selected prime exponents at cutoff H are written v>u. For every large P the marked law of P(y−Y), restricted to any fixed compact subset of (0,∞), has limiting intensity L ds. On this subset the marks in compact logarithmic bands above α, at scale P, again converge jointly to the ordinary Poisson process of intensity dr/r independently of the residual position.

Indeed the proof of conditional-poisson-marks.md uses only points on the left of y in this case. With a shift S≥0, both endpoints of [y−S−t,y−S] remain at or below y. For exponent bands above one the full tested interval is already strictly below y and additional positive shifts move it farther left. The near-one error uses the same left half-ball upper bounds when the tested interval is strictly negative. Factorial moments, deletion of distinguished prime bits, and truncation of the near-one band therefore give the claimed marked limit. Its moving-endpoint version follows by endpoint squeezing on compact sets.

In particular, with a designated smallest prime dyad P≈H^v₀ and a fixed cutoff H^ℓ with ℓ/v₀>α by a fixed margin, prescribing absence of every mark between H^ℓ and H multiplies the residual limiting density by ℓ. Indeed the corresponding endpoints at scale P are ℓ log H/log P and log H/log P, whose quotient is ℓ. This holds uniformly along sequences of such dyads with compact parameter margins.

For actual top ranks one first prescribes this common void, then reinserts the designated prime or pair at its independent Bernoulli odds. The residual is sampled strictly below y: the smallest designated prime of scale P contributes ≍1/P, whereas the signed target displacement is O(1/H)=o(1/P). The uniform integrated upper and lower kernels use only an equicontinuous family supported in a compact subset of (0,∞) of the reflected variable P(y−Y). The residual void limit just proved suffices regardless of the sign of I. For pairs the cutoff ℓ can approach the smallest rank u from below through narrow bins. This recovers the usual actual-rank density dv du/v wherever the separated two-prime estimate is exact, or its stated multiple for a lower kernel. Use the strictly positive minorant procedure in lower-laws-for-actual-top-prime-ranks.md for the latter. Nothing in this argument normalizes by the unknown-side window mass.

## Disjoint contributions

For fixed compact rank boxes away from endpoints the contributions below are probabilities of disjoint marked events, divided by L|I|/H. Exhaust the boxes and then their open regions.

* The largest mark v>α has limiting mass 1−α. Pairs c<v<α and 1/2<u<v add ∫_c^α(v−1/2)dv/v. These are the first two contributions to the factor in two-prime-directional-transfer.md.
* Pairs in the replacement panels of gafni-tao-pair-kernel.md, with u<1/2, add their full mass M∈[0.007205497912247,0.007205497912248].
* Pairs j<v<c and 1/2<u<v contribute at least (1/200)∫_j^c(v−1/2)dv/v by Jia's lower kernel from sub-square-root-pair-kernel.md. Its application uses the published prime lower bound independently of any exceptional-set correction for the separate sub-half panels.
* For κ<v<α take one top prime and no other marks above (α+δ)v, where δ>0 is small and fixed. On a thin bin v∈(s,t), one may impose the stronger fixed cutoff ℓ=(α+δ)s (absence above a smaller lower endpoint forbids more marks). Choose the bin thin enough that ℓ/t>α. The residual void has factor ℓ and the designated top prime has the Baker–Harman–Pintz lower density 9/100. Refining bins gives at least (9/100)∫_κ^α (α+δ)dv. To maintain disjointness, retain from the preceding pair sectors on this v range only pairs u>(α+δ)v. At δ↓0 they exhaust them, since the sub-half panels require u>αv and α²<1/2. The additional limiting contribution is at least (9/100)α(α−κ).

Thus the complete lower factor is

    1−c − (1/2)log(α/c) + M
    + [c−j−(1/2)log(c/j)]/200 + (9/100)α(α−κ).

Substituting the rigorous endpoint bounds for M and the rational logarithm-series bounds from arithmetic/sub-square-root-pair-kernel.js encloses the displayed sum in [0.340658204851630,0.340658204851632]. The monotone smooth coordinate change between Y and X reverses sides and cancels the Jacobian in the ratio of derivatives. The existence or impossibility of a finite positive ordinary derivative remains open.
