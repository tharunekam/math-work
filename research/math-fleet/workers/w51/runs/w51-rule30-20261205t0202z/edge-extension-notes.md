# Right-edge extensions, forced clocks and dyadic returns

Let `F(x)(j)=x(j−1) XOR (x(j) OR x(j+1))`. Write `δ` for the singleton at zero. Its age-`t` row has black endpoints `−t,t`. Thus the difference between the genuine rows at ages `t,t+p` has endpoints `−t−p,t+p` for every `p>0`. The sponsor's open `EdgeObservable` conjecture would infer an eventual center disagreement from the different left edges alone. Its proven implication already includes finite initial rows. [Rule30TraceEdge](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9cf48d591785a51168f591c763de379ae7bb22b6/lean/Ruliology/CellularAutomata/Rule30TraceEdge.lean)

## A commuting right-edge extension

Let a row `x` have a rightmost black cell at `R`, and put `b=x(R−1)`. Define `E(x)` to agree with `x` below `R`, set its bit at `R` to `1−b`, put a black cell at `R+1`, and set every higher site white. This works for left-infinite rows too.

**The identity `F(E(x))=E(F(x))` holds for every such row.** At `R−1` the original OR is `b OR 1`, and the extended OR is `b OR (1−b)`. At `R` both ORs again equal one and both left inputs equal `b`. The outputs on all sites through `R` therefore agree. At `R+1`, the output of the extended row is `b`, the complement of the old unextended output `F(x)(R)=1−b`. The extended row's new rightmost black cell is at `R+2`. These are exactly the assignments prescribed by `E(F(x))`.

A row with right edge `R` is in the image of `E` precisely when its two bits at `R−1,R−2` differ. Its preimage is unique. Both of these bits toggle under `F` in the frame of the right edge. Indeed their OR terms in this frame contain the black endpoint. Hence `F(x)` is in the image of `E` exactly when `x` is. Induct on `n`, using commutation and cancellation of the injective operation `E`, to get the same equivalence for every power `Eⁿ`. On finite nonzero rows the maximal number of removable extensions is finite and orbit-invariant. Each contraction reduces the width by one and preserves the leftmost black cell.

The singleton's two bits immediately left of its right edge are initially white. In every genuine age-`t` row they both equal the parity of `t`. Its removable extension count is zero. The formal statement `singleton_irreducible` uses the pinned Formal Conjectures definition of `Rule30.state`. The sponsor's `evol_stripeSeed` gives the singleton case of extension by stripes, including its full spacetime pattern. The extension and its image criterion above apply to every right-bounded row. [TransformsSeeds](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9cf48d591785a51168f591c763de379ae7bb22b6/equivalents/Rule30Equivalents/TransformsSeeds.lean)

## A causal obstruction to using the extreme eastern difference

Write `s_n=Eⁿ(δ)`. It agrees with the singleton on the left, has a fixed checkerboard on `0≤j<n`, and its endpoint is `n`. At age `t` it agrees with `Fᵗδ` at every `j<t`, has the same fixed checkerboard on `t≤j<t+n`, and has a black endpoint at `t+n`. Its center agrees with the singleton for every `t`, including time zero.

Take two ages of this one finite orbit separated by `p`. The extreme defects are at `−t−p` and `t+p+n`. Their difference vanishes on the entire traveling interval `t+p≤j<t+n`. For `n≥p+2` there is no chain of unequal cells inside consecutive radius-one neighborhoods leading from the extreme eastern defect to the center. On such a chain the coordinate `j−t` changes by at most two per tick, and the two intervening layers are always equal. The center differences are nonetheless exactly `c(t+p) XOR c(t)` from the original singleton comparison. Thus no general argument can require a path of unequal cells from that extreme eastern defect merely from the finite common orbit and the known endpoint speeds. The example has removable extension count `n`; the genuine row has count zero.

We can also independently extend the earlier and later starter rows. The pair `s_n,Fᵖ(s_m)` has the same complete lagged center comparison and the same western endpoints as `δ,Fᵖδ`, with signed eastern endpoint gap `p+m−n`. This construction permits every integer gap. Taking `n=p+m` aligns both eastern endpoints. These two independently padded rows need not be two ages of a common finite orbit.

## Which forced observations survive

At genuine age `N≥1`, prescribe *any* center clock having the correct initial bit and evolve the positive sites. The operations of setting the next center bit and extending the right edge commute. After a tick the edge lies at least at site two; its penultimate site, used by the extension operation, is positive and unaffected by setting the center. Thus extending any number of times at the restart preserves the entire driven row at all sites strictly below `N+t`, where `t` is elapsed time. This gives equality at site one throughout whenever `N≥2`.

For `N=1,t=0`, write `b` for the center. The possible change at site one from `1` to `1−b` leaves the masked observation `b OR e` equal to one. For `N=0`, a clock made by repeating the first positive-length block of the actual center has `c(0)=c(1)=1`. The driven positive rows at time one therefore are the genuine age-one rows, and the same argument applies from there. The initially black center masks any difference at site one at time zero.

Consequently every sampled-period clock, including a wrong one, has the same masked eastern trace after padding. Its inferred western cells are identical at every depth since the first inverse step is `x₋₁(t)=c(t+1) XOR (c(t) OR e(t))` and every subsequent step uses only known western columns. For `N≥2` the two penultimate bits of the inferred restart are fixed at nonnegative physical sites, so every candidate already has the true irreducibility property. For `N=0,1` this property can test one or two inferred western bits only.

For a dyadic probe with original depth `d>0` and `N≤d`, the elapsed time is `2^d−N`, the unpadded edge sits at `2^d`, and the physical site is `2^d−d`. This is strictly below that moving edge. The forced detector bit at this same site and time is therefore invariant under padding for every sampled clock. Its new depth measured from an edge extended `n` times is `d+n`.

If instead the detector is moved to depth `d` from the *new* edge, its physical site becomes `2^d+n−d`. For `d>n` it reads original depth `d−n` at the same time. For `1≤d≤n` it reads the stripe. Its genuine value in this latter case is one exactly when `n−d` is even, since the globally stationary stripe is black at even positions and `2^d` is even. A zero reference for every depth is a property of the original seed.

## Triangular rewind

Include the black endpoint as right-profile bit zero and read farther west as depth increases. With missing negative-depth inputs white, the map is

    T(a)₀ = a₀
    T(a)₁ = a₁ XOR a₀
    T(a)ⱼ₊₂ = aⱼ₊₂ XOR (aⱼ₊₁ OR aⱼ).

Its inverse recovers successive input bits once the preceding two are known. This works for either initial edge bit. For any two prefixes agreeing strictly below depth `d`, every iterate of `T` preserves their XOR difference at `d`. To see that each prefix through `d` returns in `2^d` ticks, induct on depth. After the previous return time the lower prefix agrees and the next bit may have flipped. One more block of the same length gives exactly the same XOR change, hence restores that bit too. Thus `T^(2^d−d)(a)_d=T^(−d)(a)_d`. The standalone Lean module supplies both cancellations, prefix locality and this uniform return identity. The published right-diagonal period results contain sharper least periods for the actual singleton. [Rule30RightPeriods](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9cf48d591785a51168f591c763de379ae7bb22b6/lean/Ruliology/CellularAutomata/Rule30RightPeriods.lean)

A wall prefix through absolute age `d` determines the driven row at that time on sites `0,...,d`. Subsequent boundary ticks cannot affect its moving depth-`d` ray. Its dyadic probe can therefore be read by rewinding this known right profile `d` times. Equivalently, complete the restart row at `N` with the west decoder. Rewinding the resulting right-bounded row `N` steps gives a virtual age-zero ancestor. Its depth-`d` bit is the probe. The triangular inverse preserves the first differing depth, so a first incorrect west bit at physical site `−k` at age `N` yields the first phantom ancestor bit at physical site `−(N+k)`. A universal argument that every sampled clock has a phantom bit remains open.

`python check_orbit.py` checks the edge identity and invariant on all 1,023 nonempty words of width at most ten, both triangular inverses and the dyadic identity on all 1,022 prefixes of widths one through nine, and 24,192 pairs of arbitrary wall-driven rows across 4,032 clocks and finite eastern starts. These tests exercise the algebra independently of the original conjecture.
