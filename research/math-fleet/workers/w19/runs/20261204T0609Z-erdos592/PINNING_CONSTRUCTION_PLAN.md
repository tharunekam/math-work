# Constructive route to the countable ClassB theorem

This note specifies actual maps and the order-type obligations they need. It does not assert that uncompiled draft theorems have passed Lean. Verification status remains in the individual source manifests and checker receipts. The full Erdős 592 classification remains unresolved even if this known negative region is formalized.

The primary reference is Galvin–Larson, *Pinning countable ordinals*, printed pp357–359, [scan](https://www.impan.pl/shop/en/publication/transaction/download/product/100687). The constructions below are written independently against the canonical `W19PinningTransfer.IsPinning` and `Pins` interfaces. The finite countergraph is the accepted OMA Specker proof retained with its Apache-2.0 license in `known-region-reference/`.

## 1. Exact pinning property

For a function f between well-orders V and W, `IsPinning f` means that every S ⊆ V with `typeLT S = typeLT V` satisfies `typeLT (f '' S) = typeLT W`. The map can collapse points and can fail to preserve order. The image statement is consequently a genuine extra property; an ordinary embedding argument does not supply it.

The root-owned transfer module pulls back a triangle-free countergraph along any such map. Thus an actual map pinning ω^β to ω³, followed by the accepted Specker cube countergraph, proves `¬ Ramsey β`.

## 2. Square pinning from a countable principal order

Draft module: `W19PinningSquare.lean`.

The target statement is:

```lean
∀ α : Ordinal.{u}, α.card ≤ ℵ₀ →
  IsPrincipal (· + ·) α → ω < α → Pins α (ω ^ 2)
```

Take a surjective enumeration e : ℕ → V and an injective code c : V → ℕ. Let b_n be the maximum of the first n+1 enumerated points, and let k(x) be the first n for which x ≤ b_n. The rank k is monotone, and each bounded collection of ranks is contained in a bounded initial segment of V. Define

\[
f(x)=(k(x),c(x))\in\mathbb N\times_{\rm lex}\mathbb N.
\]

If a full-type subset S had only finitely many infinite k-fibers, choose N above their ranks. Its rank-<N prefix has type less than α. Its rank-≥N tail has type at most ω: each initial segment of that tail is a finite union of finite rank fibers and is therefore finite. Since ω < α and α is additively principal, the ordered sum of that prefix and tail has type less than α, contradiction.

Therefore S has infinitely many infinite rank fibers. Choose these ranks increasingly; within each fiber, the injective code has infinite image in ℕ. Increasing enumerations of the ranks and each coded fiber explicitly embed the natural lexicographic square into f[S]. This establishes the exact image order type ω².

Countability is used only to obtain e and c. No unproved partition theorem or infinite Ramsey theorem is used. The result includes every countable ω^δ with δ ≥ 2, including transfinite δ.

## 3. Successor-product pinning

Draft module: `W19PinningSuccessor.lean`.

The target interface is:

```lean
0 < α → IsPrincipal (· + ·) α → Pins α β →
  Pins (α * ω) (β * ω)
```

On the lexicographic carriers, use the blockwise map

\[
F(n,a)=(n,f(a)).
\]

The order-type lemma needed here is stronger than the finite-fiber lemma in the square construction: if k : V → ℕ is monotone and every fiber has type strictly below an additive principal α, then `typeLT V ≤ α`. For each N, the finite key prefix has type <α by ordered-cut induction and principality. Every initial segment Iio(x) lies in the prefix k(x)+1 and hence has type <α. If the total type exceeded α, `Ordinal.typein_surj` would produce an initial segment of type exactly α, contradiction. No uniform strict upper bound on the individual fiber types is required.

Now a full α·ω subset S must have infinitely many full-α blocks. Otherwise its first N blocks have type at most α·N, and its remaining blocks have type at most α by the preceding lemma. Hence its total type is at most α·(N+1), strictly below α·ω. On the infinitely many full blocks, the original pinning map gives image type β in each block. Choosing these blocks increasingly and embedding a copy of β into each image gives full β·ω image type.

Combining this with square pinning gives

\[
\omega^{\delta+1}\longrightarrow_{\rm pin}\omega^3
\qquad(\delta\text{ countable},\ 2\le\delta).
\]

The draft therefore ends with the canonical negative statement for every countable successor exponent δ+1 ≥ 3. That is a substantive transfinite subregion of ClassB, while decomposable limit exponents remain separate.

## 4. Decomposable limit exponents: exact map

Let η be countable, limit, and not additively indecomposable. Choose

\[
\eta=\rho+\sigma,\qquad \rho\ge\sigma\ge\omega,
\]

using the last indecomposable summand in the expanded Cantor normal form. Write A = ω^ρ and I = ω^σ, so the source has type A·I = ω^η. Square pinning supplies p : I → ω². Countability supplies an injective code c : A → ω. Define on lexicographic blocks

\[
F(i,a)=(p(i),c(a))\in\omega^2\times_{\rm lex}\omega.
\]

The target carrier has type ω·ω² = ω³. The map is generally neither injective nor monotone.

For S of full source type, let N be the set of indices i whose S-fiber is infinite. Two independent bounds are needed:

1. The part of S lying in finite fibers has type at most ω·I. Each finite ordered fiber embeds into ω; putting these embeddings into the corresponding I-indexed blocks proves the bound. Since σ ≥ ω, `1 + σ = σ`, so ω·I = ω^(1+σ) = I < A·I.
2. The part lying over N embeds into N ×lex A, so its type is at most A·type(N). Additive indecomposability of A·I implies that removing the first, smaller-type part leaves full type. Consequently A·I ≤ A·type(N), and cancellation of left multiplication by nonzero A forces `type(N) = I`.

Pinning of p then gives `type(p[N]) = ω²`. Every j in p[N] receives the coded image of at least one infinite S-fiber, hence an infinite subset of the final ω-block. Selecting full ω² index type and infinite ω fibers yields full ω³ image type.

The bound in item 1 is the reason the limit decomposition must retain σ ≥ ω. Merely having positive σ would not make the finite-fiber part small enough. No finite scheduler calculation substitutes for this full-order-type argument.

## 5. Reusable exact interfaces for the limit proof

The following are specifications for the remaining construction, not assumed axioms:

- **Pointwise product bound.** For S ⊆ I ×lex A, if each ordered fiber has type ≤ B, then `typeLT S ≤ B * typeLT I`. Choose an order embedding from each fiber into B and assemble them with the unchanged first coordinate.
- **Two-color indivisibility of omega powers.** Any Boolean vertex coloring of an order of type at least ω^a has a color class of type at least ω^a. A complete accepted proof already appears as `Erdos591Proof.vertexPartition`, about lines 225–283 of the immutable source at commit `618a8ba165fb9d0097808c5bf546444d1790f289`, credited to @aliuyar1234. It is proved by ordinal induction, not by a literature hypothesis. Its current source is in universe zero; a port must use lifted natural rows or an explicit universe transport.
- **Full infinite-index set.** Apply that indivisibility theorem to the finite-fiber/infinite-fiber partition of S; the finite side is too small by item 1, so the infinite side has full type. Apply the product bound and left multiplication cancellation.
- **Limit decomposition.** For countable limit η with `¬ IsPrincipal (· + ·) η`, use the sorted expanded CNF to obtain ρ ≥ σ ≥ ω and η = ρ+σ. Countability of ρ and σ follows from their ordinal bounds by cardinal monotonicity. `W19ThreeSummands.expandedExponents_sum` and `expandedExponents_sorted` already give the finite coefficient expansion, and the new `W19DecomposableLimit` draft now supplies this last-summand argument, pending its own checker receipt.

Once these obligations and the actual map are checked, ordinal zero/successor/limit cases can assemble the complete countable ClassB theorem. Classes C, D, and E still require their own Ramsey proofs; completing ClassB would not justify a full 592 answer or upstream solution submission.

## 6. Draft completion and verification boundary

The complete proposed ClassB proof chain has now been written in disjoint source modules:

| Module | Mathematical role | Verification requirement |
| --- | --- | --- |
| `W19SpeckerNegative` | Accepted finite-exponent countergraph, including the cube | Clean narrow-import build and three axiom prints |
| `W19PinningTransfer` | Arbitrary pinning-map countergraph transfer | Root-owned source and audit |
| `W19PrincipalPartition` | All-universe omega-power vertex indivisibility and small complement | Root-owned source and audit |
| `W19PinningSquare` | Construct countable principal-order maps to omega squared | Seven axiom prints after dependencies pass |
| `W19PinningSuccessor` | Blockwise omega-product lift and successor exponents | Ten axiom prints after dependencies pass |
| `W19PinningLimit` | Explicit infinite-tail product maps | Eight axiom prints after dependencies pass |
| `W19DecomposableLimit` | Last-CNF-summand decomposition and countability transport | Two axiom prints after the checked arithmetic dependency |
| `W19ClassBNegative` | Full countable ClassB assembly and the exact hB interface | Final source build and two axiom prints after the entire chain passes |

The owned drafts contain no placeholder proofs or new axioms. This syntactic fact does not establish that they elaborate. The individual manifests intentionally retain `DRAFT_UNVERIFIED` until the actual dependency builds, source compilation, forbidden-token checks and axiom audits have succeeded. Compiler repairs, source hashes and receipts must remain synchronized. No full ClassB result, and no full Erdős 592 solution, is claimed by merely writing this chain.
