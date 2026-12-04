# Finite-depth branching below the full alphabet type

This is an independently derived proposed replacement extraction theorem, with Lean verification tracked separately. It does not establish Class E or the remaining three-summand classification.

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
