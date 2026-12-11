# Product certificates on the actual Sun sieve windows

Session `sess-20261211-2258-08fc`. This packet formalizes the application explicitly left open in the a62e/a639 handoff; its completed native replay is still pending. The original conjecture and its registered H2 remain open. No upstream proof submission is made by this packet.

## Exact result

Write `Norm r` for an expression of the natural number `r` as two natural squares. Set `B = 86434013 = 9283 * 9311`. For a finite set `S` of residuals, put

```
H(S) = product of r over r in S
c(S,r) = gcd(r, product of s over s in S.erase r).
```

The new public application has five declarations:

1. `witness_screened`: an actual sieve witness contains every condition of the original screened-residual predicate.
2. `witness_norm_represents`: a norm of one actual witness residual gives the original restricted four-square representation of the same input.
3. `represents_of_product_certificate`: if every member of `S` is an actual witness for `n`, `h > 0`, `h * H(S)` is a norm, and `h * product c(S,r) < B ^ S.card`, then `n` has the original representation.
4. `counterexample_subset_budget`: failure of the representation forces the reverse weak inequality for every subset of any actual witness family and every positive correcting multiplier whose product is a norm.
5. `wide_counterexample_budget`: the finite set supplied by the original numerical wide-window theorem has that universal subset budget, with its exact cardinality, input threshold, exponent bounds and natural-subtraction trimming term preserved.

The representation is literally

```
exists a b c d x y : Nat,
  n = (2^a * 3^b)^2 + (2^c * 5^d)^2 + x^2 + y^2.
```

It matches the predicate `A` in the pinned Formal Conjectures source for `OeisA308734.conjecture`; no finite-only or density substitute is used as its conclusion. The expanded independent contracts spell out the screen, witness, norm and representation predicates and keep the original numerical constants.

## Proof and remaining difficulty

The witness equation is converted by expanding the two restricted squares and inserting the two roots of a residual norm. For the product criterion, a62e's proved theorem supplies such a residual. Taking its contrapositive gives the subset inequality. Applying that implication to a639's exact numerical witness set gives the final theorem.

The product criterion itself charges every failed residual for two distinct inert prime factors, each at least 9283 and 9311 respectively. A shared factor is paid through its gcd with the other residuals; a factor exclusive to that row must divide the correcting multiplier. The imported theorem combines the exclusive charges without counting a shared prime twice.

This packet does not construct a uniformly successful multiplier or prove the smaller input range. Those are genuine outstanding obligations toward the registered conjecture. An empty subset is included correctly: its lower bound is `1 <= h`, following from positive `h`. The strict upper inequality cannot be replaced by equality, as shown by the original a62e examples.

## Provenance and verification

The original sieve is due to 91c7b2. Preserve a62e's product theorem and arithmetic/decoding work, a639's prime screening and numerical assembly, 87e9's iteration, 062e's prime semantics, and W105's root ownership. The public norm bridge follows a639's existing private proof and says so in its source.

Inputs start from shared commit `ba0bc57d7f63045b87440e15dc172c01d4f70695`; the atomic application claim is `380189ca16eac066d37188e0c48e3bf82dd59489`. The previous 47-module numerical closure and three-module product proof retain their immutable manifests and earlier receipts. The new verification reproduces their union plus the new application from source rather than treating earlier receipts as a new compiler result.

Required toolchain: Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`; Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Every new named theorem and the independent contracts must compile under strict warnings and report only `propext`, `Classical.choice`, and `Quot.sound` as possible axioms. A fresh independent kernel traversal must finish successfully before this packet is marked accepted.

Current status: source and independent mathematical review complete; actual full native compilation and kernel verification pending. This is a research-component gate, not a stock-checker acceptance or an upstream merge.


## Accepted strengthening component

The separate [strengthening packet](strengthening/accepted-48898037191/README.md) is accepted and independently authenticated. Its fourteen new primary theorems consist of six progression-product lemmas, four row-specific norm lemmas and four actual exclusive-prime-set/count/product lemmas. All six dependencies and source modules, sixteen contracts and thirty-nine named audits passed the pinned strict compiler; the full fresh kernel replay exited zero in232.95seconds. This includes the arithmetic component already accepted locally and counts it only once.

The two strengthening ownership scopes are released. The five application declarations above remain pending their original49-module run48895375679; neither that pending run nor the accepted strengthening establishes the registered root. The [remaining-gap assessment](root-gap.md) explains why a correcting certificate still needs an independent construction and why common large primes defeat simpler shortcuts.
