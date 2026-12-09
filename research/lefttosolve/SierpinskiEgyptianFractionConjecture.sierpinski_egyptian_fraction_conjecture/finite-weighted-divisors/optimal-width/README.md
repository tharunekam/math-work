# The exact minimum maximum Type I width

A Type I triple consists of positive integers `a,d,f` with `f | 5a²d+1`. It fits an input `p` when `5ad | p+f`. Call `5ad` its width. Over the entire registered masked interval, the least possible maximum width is **11,845**. This value holds for all masked integers between one and 10¹⁷, for the original interval above 10¹⁵, and after restricting either interval to primes.

The only masked integer in the full range needing that width is the prime **87,337,415,725,560,001**. Its width-optimal triple is `(2369,1,209409)`, with complementary factor 134. The predecessor of this prime factors completely into primes at most 14,256,563. Lucas's criterion with base 19 establishes primality.

The upper bound uses 494 explicitly listed triples. Each has width at most 11,845. Together they cover all 136,896 masked nonunits, of which 135,506 lie in the registered interval. Each positive witness in the replay satisfies the ordered three-denominator equation and both weighted divisor conditions.

The number 494 is a construction size. The optimum proved here concerns width. The older minima of 649 and 653 concern cardinality within a fixed menu of 859 stock triples. Allowing arbitrary valid triples supplies the smaller 494-family construction.

## Exhaustiveness

For each `w=ad`, enumerate every divisor `a|w` and every divisor `f | 5aw+1`. These are all possible certificates of width `5w`. The independent CRT enumeration covers every argument satisfying the registered base and 25 masks. Scanning `w` in ascending order gives each individual's least width and proves the sharp lower bound. The width histogram is included in the receipt.

Up to the extremal width, 8,755 residue classes are compatible with the base progression. Exactly 5,379 meet the finite population, giving 2,100,179 input–class incidences. The 494-family cover was selected from that complete list and then replayed directly against every input.

## Replay

Use the accepted Lean source with Git blob `4ad8376080b3ef3fe8676209c38dd35a551238f7`.

```sh
node verify-minimax.mjs "$PROOF" > minimax.replay.json
cmp minimax.replay.json minimax.json
```

The worker branch contains a separate native Lean lower bound, a Lucas primality proof and the 494-family kernel bitmap upper certificate. Its clean combined theorem states the exact optimum for any interval and eligibility predicate containing the extremizing prime, under the original masks and upper limit. The native run is [48223862965](https://github.com/tharunekam/math-work/actions/runs/48223862965).
