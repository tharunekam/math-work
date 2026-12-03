# Remaining obstruction after the maximum principle

Date: 2026-12-03. This records unsuccessful routes and precise limitations; it is not a proof of the root.

The maximum principle in `STRUCTURAL_BRIDGES.md` proves that a first binary departure in `(2^k,2^(k+1))` forces the whole infinite system to have shortest length at most `k`. Thus a counterexample would be a finite-order additive basis with unique shortest representations and with gaps tending to infinity. The latter strengthening follows from the existing result that each positive difference occurs for at most two pairs of denominations.

## A strong quadratic restriction

Under the same existing difference bound, each denomination `d` has at most one partner `x` for which `x+d` is a denomination. Indeed, two different pairs `(x,x+d)` and `(y,y+d)`, with `x<y`, force `z=x+y+d` by the two equal two-coin representations. Since `d` is itself a denomination, the equality `z+d=(x+d)+(y+d)` forces `z+d` as another denomination. Then `(x,x+d)`, `(y,y+d)`, `(z,z+d)` are three pairs with the same positive difference, contradicting the bound.

Consequently, two-coin sums that shorten to one coin define a matching on denominations; a doubling is a self-partner. Binary-prefix coins whose doubles already occur cannot participate in any other such shortening. This is the source's stronger difference lemma, derivable from the already-checked pair closure and three-step obstruction. It does not yet control shortening of three or more coins.

## Why several tempting arguments do not finish

- A bounded number of coins per total does not by itself bound denomination gaps. Sparse additive bases exist; the shortest-representation uniqueness must enter the proof.
- A bound on repeated *coin* differences does not extend directly to bounded-length represented totals. In the binary system, `2^j+1` and `2^j+2` are infinitely many pairs of two-coin totals differing by one. Their normal forms share the large coin.
- A finite Apéry proof produces a witness whose size depends on the truncation maximum `M`. A gap that tends to infinity can still be much smaller than that witness. The finite criterion `(M−1)^2` therefore does not pass to the infinite system without another uniform estimate.
- The canonical greedy algorithm cannot be assumed optimal. The finite system `{1,4,6}` has uniquely optimal representations while greedy fails at 8.
- Finite-color/Hindman reasoning gives a monochromatic finite-sums set for the bounded length function. It does not immediately give a finite-sums set of *denominations*: several-coin optimal representations of those totals can change entirely from one total to another. An actual descent in representation length would need proof.
- The normal forms form a downward-closed monomial family, but this fact alone is insufficient. A proposed family must also satisfy that every excluded monomial has *strictly larger cardinality* than the included representation of its value. Arbitrary unique digit decompositions can fail that stronger condition through equal-length alternatives.

## Two concrete remaining targets

1. Prove that finite-order additive bases with the uniqueness condition and the initial binary prefix cannot have gaps tending to infinity.
2. Prove the stronger binary extension estimate suggested by the computational agent: after inserting `A=B+r` following a binary prefix through `B`, every later denomination has a successor within `r`. Current finite computations support this estimate but do not establish it for arbitrary `k` and `r`.

No asserted uniform bound or full theorem is hidden in these formulations. The numerical-semigroup literature located in reconnaissance discusses unique Apéry expansions and eventual factorization lengths, but no retrieved theorem was shown to establish either remaining target.
