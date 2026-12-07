# Smallest ordinate of a six-input chart

On any positive integral chart with three distinct positive coefficients and six distinct positive integral inputs, the smallest positive square root exceeds **300**. The second smallest exceeds 100,000 and the third smallest exceeds 1,000,000 by the companion results. These bounds hold without primitivity: dividing the coefficients by their greatest common divisor and multiplying each input by that divisor preserves every square root.

The 4,772 factorizations of \(y^2\) into three distinct factors greater than one at \(1\le y\le300\) give 4,748 primitive charts. For factors \(u<v<w\), set \(x=\gcd(u-1,v-1,w-1)\) and divide the three differences by \(x\). The 300-ordinate condition places no other height cutoff on the chart. The original complete fixed-fiber solver on these 4,748 models terminated on 13,252 square-class records and gave 6,005 positive square roots.

| Exact number of positive inputs | Primitive charts | Smallest attainable ordinate in this class | An attaining chart |
|---:|---:|---:|---|
|1|3,671|10|(1,4,9)|
|2|921|6|(1,2,5)|
|3|136|12|(1,2,23)|
|4|16|30|(1,2,149)|
|5|4|18|(1,2,53)|

All five minima are attained at input one. Exactly four of the charts have five marks: (1,2,53), (1,5,26), (1,10,1407) and (1,24,97). The four JSON chunks include every root and terminating square-class certificate. [Complete replay](verify-one-small-ordinate.mjs) · [Data and digests](one-small-ordinate-summary.json) · [Two small ordinates](TwoSmallOrdinates.md)

## Closure under preserving both ratios

Start from all 5,042 primitive charts with at least two positive ordinates at most 100,000. Pick **any** two of their positive inputs, including inputs with arbitrarily large ordinates. Replace the triple and the input pair by any primitive chart and any positive integral inputs having the same ordered input ratio and the same positive ordinate ratio. Iterate on the resulting curves at all their positive inputs. Exactly **5,067** primitive charts occur in this closure, and none have six positive inputs.

There are 7,181 initial choices of input pairs and 7,157 distinct pairs of ratios. The finite interval for the first two scaled coefficients in the two-ratio reconstruction tests 39,885,909 values of the middle coefficient. The 10,757 exact scaling identities yield 7,254 positive input pairs with both actual integer square ordinates, hence 73 proper replacements counted with their sources. In 7,108 ratio cases there is exactly one chart-and-input-pair realization, and in 49 there are exactly two. Twenty-five different destination charts lie outside the initial set. Each has precisely two integral inputs in total. Applying the same reconstruction separately on all 25 returns just themselves and initial charts, certifying closure at every iteration. The 25 additional charts therefore all have two marks, in addition to the earlier 4,111 two-input charts.

The earlier search restricted both source ordinates to 100,000. Its 24 new charts occur here. The remaining destination comes from (24,25,1092649) at inputs 1 and 70. The other primitive chart is (12,42049,1092649), with exactly inputs 1 and 70 and positive ordinates 772850 and 435125251. This recovers the earlier absolute-input result by an independent ratio reconstruction. [Two-ratio derivation](TwoRatioShapes.md) · [Complete closure replay](verify-all-input-ratio-closure.mjs) · [All proper transitions and extra fibers](all-input-ratio-closure.json)
