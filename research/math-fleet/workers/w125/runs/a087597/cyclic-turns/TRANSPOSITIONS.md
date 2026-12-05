# Transpositions cannot preserve a square-denominator input

Let a padded decimal word of width `w` represent the integer `B`, and put `Q=10ʷ−1`, `s=sf(Q)`. Transposing two distinct digits at different places changes the residue of `B mod s`. In particular, **two words related by a single nontrivial digit swap cannot both give input fractions `B/Q` with square reduced denominator**. This statement uses the input fraction alone.

If the two positions are `i,j`, the value changes by `±a(10ⁱ−10ʲ)` for some `1≤a≤9`. The full scalar-phase theorem makes this nonzero modulo `s`. On the other hand, a square reduced denominator for `B/Q` requires `s|B`, since any prime of odd valuation in `Q` which does not divide `B` would retain its odd denominator valuation. [Injective decimal phases](SCALAR_PHASES.md)

Every cyclic rotation of such a word also has residue zero modulo `s`: rotation is multiplication by a power of ten modulo `Q`. A nonidentity rotation of a primitive word is distinct and has the same digit multiset. Two distinct rearrangements that disagree in just two positions differ by a transposition, and disagreement in a single position is impossible. Thus a primitive input word of square reduced denominator differs from every nonidentity rotation in at least three digits. For a binary alphabet the distance is even, so it is at least four.

## Constant-weight binary bounds

Choose any two distinct decimal symbols and fix the number `k` of occurrences of the larger symbol, with `1≤k<w`. For **any fixed residue** modulo `s`, the family of words in that residue has Hamming distance at least four. Identify each word with the `k`-element set of its larger-symbol positions. Two of these sets cannot share `k−1` positions, since their words would differ by a swap. If `N` is the number of sets, each of their `k` subsets of size `k−1` belongs to at most one, yielding `Nk≤binom(w,k−1)`. Using their complements also gives `N(w−k)≤binom(w,k+1)`. Therefore

```
N ≤ floor(binom(w,k)/(max(k,w−k)+1)).
```

A primitive qualifying word contributes `w` different rotations to its residue-zero fiber. A singleton support gives `N≤1`, and a support of size two at `w≥4` gives `N≤w/2`. The remaining width-three, size-two case has singleton complement. Hence **each symbol in a primitive nonconstant binary square-denominator input occurs at least three times**.

If one symbol occurs exactly three times, its positions form a cyclic Sidon set: all six ordered nonzero differences are distinct modulo `w`. Two pairs with the same difference would make a nontrivial shift intersect the three-point support in at least two points. Its Hamming distance from the original would then be at most two, contradicting the rotation bound. In particular this case requires `w≥7` and admits no antipodal pair.
