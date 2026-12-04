# Finite-depth branching below the full alphabet type

The bounded extraction, the natural alphabet case, and their actual shortlex word-family wrappers have clean Lean builds and permitted-axiom audits. It does not establish Class E or the remaining three-summand classification.

Let A have well-order type α = ω^(ω^ξ) with ξ>0. Fix β = ω^δ with 1<β<α; the point is that the demanded branching type is **strictly below** the full alphabet type. Fix l≥1. For an arbitrary set S of words of a fixed length n, use the usual lexicographic order. S has zero levels of β-freedom if it is nonempty. At positive depth, there may be a skipped common prefix; at the chosen split the set of legal next symbols whose remaining suffix families have l−1 levels of β-freedom must have order type at least β. Thus the recursive test in length n+1 is: either one first-symbol suffix already has l levels, or the rich first-symbol set for l−1 has type at least β. This is the freedom notion for fixed-length words, with a smaller branching threshold.

For a family of **strictly increasing** words, removing the first symbol gives the actual suffix family subject to all original conditions, including that later symbols exceed the removed one. The proof uses these exact subfamilies, without assuming the converse that an arbitrary increasing suffix can be prepended. In fact no monotonicity condition on words is needed: any subset of the full tuple carrier is allowed.

### Fixed-length estimate

Write B(k,n)=α^k · β^(2n+1). If S has no k+1 levels of β-freedom, then type(S)<B(k,n). Every B(k,n) is an additive-principal ordinal (a power of ω). For n=0, the empty word is the only possible word, giving type≤1<B(k,0). Induct simultaneously on tuple length, uniformly in k and the family.

In the n+1 step, separate the points by whether their first symbol has a suffix family with k levels. The rich key set has type <β since otherwise it would be a legal split at the root. Every individual rich or poor suffix still lacks k+1 levels, because a split inside it is also reachable from the original root. By the length induction, each rich fiber has type <B(k,n). Their ordered union has type ≤B(k,n)·β=α^k·β^(2n+2)<B(k,n+1).

If k=0 the poor suffix families are empty by the definition of zero freedom. This proves the strict bound for l=1, including the possibility that no legal word exists. If k=j+1, each poor suffix lacks j+1 levels. Its type is <B(j,n), and the type of all poor first symbols is at most α. Consequently the poor part has type at most B(j,n)·α=α^(j+1): β^(2n+1) is positive and is <α by multiplicative principality of α, hence it is absorbed on the left of α. This too is strictly below B(k,n+1).

The rich and poor parts can interleave. Ordinal addition in an arbitrary order would not justify the conclusion. Two-color vertex indivisibility at the omega power B(k,n+1) shows that a union of two subsets each of smaller order type still has smaller order type. This completes the strict fixed-length bound.

### Length-first conclusion

A shortlex family has length ranks 0,1,… in increasing order, with each complete length-n fiber ordered lexicographically as above. Since B(k,n)<α^(k+1) for every n, the absence of k+1 levels in every slice would imply its entire type is ≤α^(k+1), by the verified countable monotone-small-fiber lemma for the additive-principal ordinal α^(k+1). Therefore total type greater than α^(k+1) already forces some fixed-length slice with k+1 levels of β-freedom. A full α^ω family admits such slices for every finite positive depth. These conclusions concern length-first ordering; the unrestricted countable-order embedding into ordinary lex order prevents making the same inference there.

The outstanding application obligation is to show that below-alphabet branching suffices for the desired finite natural-leaf interleavings of Schipperus's actual representations. The theorem cannot provide α-freedom by taking a limit in β: the witnesses and even the selected slice may depend on β.

### Feeding a smaller branching threshold into the next word level

For the finite hierarchy W₀=ℕ and Wⱼ₊₁=shortlex words over Wⱼ, let αⱼ=type(Wⱼ), so αⱼ₊₁=αⱼ^ω. To request K lower splits in a subset of Wⱼ it suffices, by the proposed bound above, to have type greater than αⱼ₋₁^K. At the previous extraction level, one can therefore demand an omega-power branching threshold strictly between αⱼ₋₁^K and αⱼ (for example αⱼ₋₁^(K+1)). A rich set of successor symbols whose type reaches that threshold is itself a large family of Wⱼ words, to which the next extraction can be applied. Every selection has to be interpreted in the original subset; the choices may change with its already selected prefix. This explains why full alphabet branching is not necessary merely to descend a finite number of word levels.

The final natural alphabet uses a different estimate. For a fixed-length subset of natural tuples with no k levels of full-ω freedom, its type is strictly less than ω^k (k≥1). Induct on length. Rich first keys form a finite set: otherwise they would have type ω. Their fibers each have type <ω^k by the length induction, and a finite ordered sum of ordinals <ω^k is still <ω^k. For k=1 the poor part is empty. For k>1 its individual fibers have type <ω^(k−1), so the countably many ordered fibers have total type ≤ω^(k−1), again <ω^k. Vertex indivisibility combines the interleaved parts. Across all lengths the resulting bound is ≤ω^k. Consequently shortlex type above ω^k yields a fixed slice with k levels of actual infinite-natural branching, permitting fresh labels above any *previously* fixed finite maximum.

This threshold cascade still does not automatically handle the intermediate, unchosen leaves emitted by a skipped prefix or suffix, nor ensure two independently extracted words produce a prescribed mutual level pattern. Those are the outstanding realization statements. A statement proved for the independent word hierarchy must also be related to the actual ordinal representations on which the graph is defined.

### A specific boundary trap for naive leaf coding

Writing the flattened raw natural leaves as strictly increasing cumulative gaps (new cumulative label equals preceding label plus one plus the next raw natural) fixes global monotonicity but not the pattern realization. Prepending 0 to every bottom natural word is a strict order embedding of the length-first word order: lengths all increase by one and the fixed-length comparison skips a common zero. Applying this embedding in every coordinate of each higher word gives a strict embedding at every finite height. Its image is a full copy. Yet on this image the first leaf of every bottom word has raw value 0. Thus every transition from one bottom word to the next has two consecutive cumulative labels differing by exactly one, even when their lowest common ancestor is higher. No natural label from another vertex can lie strictly between them. In the four-level archived pattern, an internal isolated fourth-level run of the first vertex requires an opposite-owner label across such a structural boundary. Therefore a direct graph defined only from these unaugmented cumulative raw leaves does not realize that pattern in every full copy. This is a limitation of that encoding, not the Schipperus theorem or the below-alphabet freedom estimate.

## Checker records

| Verified helper | Audited declarations | SHA-256 of Lean source |
| --- | ---: | --- |
| `W19FreedomCounterexample` | 11 | `ca6cdc1f643183b588c2b2276268c559c48a5afcc43678dd3167b36c09547165` |
| `W19FreedomBounds` | 10 | `c2c7febdc33a978c9ae5342cf3e5dfa7eff8151211513aa2d4df66d734cdfe32` |
| `W19BoundedFreedom` | 3 | `4942ee7a690e02eed5897abaf0a158446f6f573dd3db2f59ded17dcbc15c5b1e` |
| `W19NaturalFreedom` | 5 | `22b0333c21d761f9b9debf05d87bdcc4efe2339ffb6bea5a9f577a94bb263189` |
| `W19ShortlexFreedom` | 10 | `be759b1f743b56586b563bb0b77bf282d116feba9371fc838755129782e6f938` |

Raw commands, toolchain pins, exact outputs and statuses are in the corresponding `lean-verifier/results/<module>/receipt.json` and `<module>Audit/receipt.json`. All source outputs were empty, all source/audit exit statuses were zero, and the printed axiom sets contained only `propext`, `Classical.choice`, and `Quot.sound`. These are helper checks, not the root Erdos592 checker.
