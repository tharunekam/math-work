# Binary-mask ray extraction

`MaskRay.lean` contains the byte-identical checked `RankStep.lean`, followed
by a new candidate suffix. It states that a failed payment formed from one
actual coin at least `2^k` and distinct binary powers below `2^k` contains
a minimal failed submask. Its least digit is the step of a whole ray whose
rank is bounded by the surviving mask cardinality, and its scaled binary
chain is available through `2^k`.

The new declaration is `OMA.CoinMaskRay489584.failed_mask_ray`. It is a
candidate pending its own exact kernel receipt; the checked prefix does
not establish the suffix. The original MO 489584 root remains unresolved.
