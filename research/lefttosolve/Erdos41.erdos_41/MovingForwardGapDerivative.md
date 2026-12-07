# Small forward increments of the full difference count

Let `A` be a set of natural numbers with the original `NtupleCondition A 3`. Write `m(H)` for the number of its sites in `[1,H]`. Write `G(H)` for the number of distinct positive differences at most `H` between any two sites of the entire set. All ranks, widths and translations below are natural numbers.

## A finite moving window

Suppose `H ≤ p m(H)³` for every `H ≥ n`. Fix an integer `M ≥ 0` and put `b = 8(p+1)` and `k = 2bM+1`. For each `s > 0` with `s³ ≥ n`, set `R=s³`. There is a genuine site `a ∈ A` with

    R < a ≤ b^(3k) R,
    M³ a (G(a+R)−G(a))³ < R³.

The statement and the exact constants are in `ForwardMovingDip.dip`. The proof uses the unconditional inequality `Σ_a [G(a+R)−G(a)] ≤ 2R` over every finite set of old anchors, established in `FullForwardGapCount.sum`. A positive signed value has a unique high endpoint and an unordered negative pair, so it contributes at most twice.

To find many anchors, use the fact that each ordered increasing pair of sites below `t³` yields its own gap. Combining that pair bound with the translated-gap budget gives `m(t³) ≤ 5t` for every positive integer `t`. The assumed floor gives `8t ≤ m((bt)³)` at each visited scale. Thus the half-open band `(t³,(bt)³]` contains at least `3t` sites. The formal proof uses the weaker bound `t`.

Take `t=s b^i` for `0≤i<k`. These bands are disjoint. If each of their anchors satisfied `b M t [G(a+R)−G(a)] ≥ R`, each band would spend at least `R` after multiplying its increment sum by `bM`. All bands together can spend at most `2bMR`, whereas `kR>2bMR`. A failing anchor satisfies the asserted bound because `a≤(bt)³`.

The integer floor follows whenever the original counting liminf is nonzero. Indeed, if no such floor existed, for each positive integer `p` the opposite inequality `p m(H)³ < H` would hold cofinally. The already checked real reduction `CofinalZeroRatio.zero` would give the original zero liminf. Thus for any fixed `M`, a hypothetical counterexample has a constant `L` such that every sufficiently large cubic width has a small-increment anchor in `(R,LR]`.

## Why the critical power is obstructed

Consider anchors in that multiplicative window and a real baseline coefficient `c>0`. Suppose throughout `[R,(L+1)R]` the quantity `G(x)³/x²` differs from `c` by at most `e=c/(8(L+1))`. Put `g=G(a)`, `h=G(a+R)`, and `d=h−g`. Then

    h³−g³ ≥ c[(a+R)²−a²]−e[(a+R)²+a²] ≥ c a R.

Here `a≥R`, `a≤LR` and `5eL≤c`. Also `h³≤2c(a+R)²≤8ca²`. Factor the difference of cubes to obtain `c a R≤3 h² d`. Cubing and using this upper estimate gives

    c R³ ≤ 1728 a d³.

If `c≥c₀>0`, choose `M³ c₀≥1728`. The moving-window witness contradicts the last display. Therefore arbitrarily late windows of each fixed aspect satisfying these relative error bounds force the original zero liminf. The approximating coefficient may vary between windows.

The lower coefficient bound follows automatically in a hypothetical counterexample. The checked theorem `OriginalTwoSidedGapPrice.alternative` gives an eventual lower bound `x²≤C G(x)³`. Evaluating the flat-window upper bound at its first point gives `1≤2C c`. In particular, finite convergence of `G(x)³/x²` implies the desired zero liminf. A zero limit already follows from `OriginalSparseGaps.zero`.

The unrestricted problem still requires handling oscillatory gap counts throughout every sufficiently wide multiplicative window. The finite derivative bound and the implication from interval flatness impose no independent regularity on an arbitrary set.

## A discrete relative drop

There is an integral alternative to the real envelope comparison. If `a² ≤ C G(a)³`, choose `M³ ≥ K³ C`. Cubing shows directly that the small increment `Δ=G(a+R)−G(a)` satisfies `K a Δ<R G(a)`. The independently checked theorem is `RelativeForwardScalar.relative`.

At `K=8`, write `g=G(a)` and `h=g+Δ`. The strictly stronger, location-dependent consequence is

    4a h³ a² < (4a−R) g³ (a+R)².

In ratio form the normalized cubic count therefore drops by more than the fraction `R/(4a)` from the actual anchor to the point one cubic width later. The exact polynomial check is `DirectedForwardScalar.drop`. If `a=R+v`, the identity

    512(4a−R)(a+R)²−4(8a+R)³ = 4R(807R²+1640Rv+704v²)

makes strictness explicit. These two integer implications have independent stock Lean 4.33.1 receipts in `receipts/forward-gap-critical-scalars-kernel.json`.
