# The number of Type I families at the sharp width

Set the maximum permitted width to 11,845, the smallest value at which every masked input through 10¹⁷ has a Type I witness. In this class of banks, between **418 and 467** families are necessary and sufficient as lower and upper bounds for the full 136,896-input window. For the 135,506 inputs above 10¹⁵, the bounds are **412 and 467**. The exact cardinalities remain open.

The certificate lists 467 actual triples. For each input the verifier obtains the divisors and all three ordered Egyptian denominators, and checks their identity in exact integer arithmetic.

For the lower bound 2,136 masked inputs carry positive integer weights totaling 127,603. Each family of width at most 11,845 covers weight at most 306. A cover with 417 families can therefore cover at most 127,602 weighted units, one below the total. In the narrower registered interval the surviving weight is 125,791 and the same cap gives a lower bound of 412.

To check exhaustiveness, write w=ad. For every w up to 2,369 the verifier enumerates every divisor a of w and every divisor f of 5aw+1. Its admissible input residue is −f modulo 5w, so the sum in this residue class bounds the contribution from any valid triple with those parameters. The replay regenerates the full population from the masks encoded in the original accepted Lean source.

```sh
node verify-cardinality.mjs "$PROOF" cardinality.json > replay.json
cmp replay.json bounds.json
```
