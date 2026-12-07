# Terminal intervals of small physical counts at the second elliptic price

Put $C(T)=|A\cap[1,T]|$ for an infinite set of natural numbers satisfying the original Erdős 41 multiset hypothesis. Let

    p = 1544247915653983,    q = 1000000000000000,    c = p/q.

For u>0 define E_u={T≥1 : C(T)^3<uT}. One unbounded sequence of integers N simultaneously satisfies

    [ceil(qN/(pu)),N] ∩ [1,N] ⊆ E_u       for every u>0.

Consequently, for every u>q/p the upper natural density of E_u is at least 1−q/(pu). In particular at least 0.35243558377962655… of the positive integers through arbitrarily large N satisfy C(T)^3<T, in the sense of the upper limit. These consecutive times end at N. For the original real ratio below s>0 the corresponding threshold is u=s³.

## The common endpoints

At the cofinal N furnished by `OriginalCubicCounting.elliptic_cofinal`, the strict inequality p C(N)^3<q N holds. If 1≤T≤N and qN≤puT, monotonicity gives p C(T)^3≤p C(N)^3<qN≤puT. The N chosen here is independent of u. The integer interval has N−ceil(qN/(pu))+1 sites whenever its left endpoint lies in [1,N]. Dividing by N and taking the upper limit proves the assertion. The exact-predicate kernel receipt is [original-positive-counting-kernel.json](receipts/original-positive-counting-kernel.json).

## Explicit lower-density bound at the same thresholds

Let g be the concrete grid `ParameterizedPairGrid.grid SecondEllipticCubicPrice.data`, J its final index, L=q g.K(J) and U=q g.K(0). Both L and U are positive integers and L≤U. Write ρ=(L/U)^3. At every u>q/p,

    lower natural density of E_u ≥ ρ (1−q/(pu)).

The constant here is explicit. The ratio L/U measures only the finite width of this particular angular grid. Applying uniform logarithmic means can give a separate non-effective positive-density conclusion; this estimate follows from the checked finite rank shell.

To see the rank-shell input, write a_j for the zero-based increasing enumeration of A. For every positive integer t there exists i with

    Lt < i ≤ Ut,       p i^3 < q a_(i−1).

This is exactly `ChargedCubicShell.Grid.violation` at rank scale qt and physical scale p q² t³, with the checked `SecondEllipticCubicPrice.normalized` via `ParameterizedPairGrid.separates`. The map from the one-based shell is i↦a_(i−1). It is injective on that shell since L>0, and triples there inherit the original multiset condition. This is the construction appearing in `ParameterizedPairGrid.cofinal` and `MovingShellTransfer.cofinal` before the latter drops the upper bound on i. [ParameterizedPairGrid.lean](finite-packing/ParameterizedPairGrid.lean) · [SecondEllipticCubicPrice.lean](SecondEllipticCubicPrice.lean)

For an integer X≥c U³ choose the largest integer t≥1 with c(Ut)^3≤X. Apply the shell statement at this t, and set H=floor(c i³). Then H≤X and H<a_(i−1). Hence C(T)≤i−1 throughout 1≤T≤H, including when zero belongs to A. All times from floor((i−1)^3/u)+1 through H belong to E_u. Their number is at least

    H−floor((i−1)^3/u) ≥ (c−1/u)i³−1 ≥ (c−1/u)(Lt)^3−1.

Maximality gives X<c U³(t+1)^3. Divide the last bound by X. Since t tends to infinity with X, the lower limit is at least (1−1/(cu))(L/U)^3. Equivalently the selected H satisfy liminf H/X≥ρ and, at each selected H, the terminal interval density has lower limit at least 1−1/(cu), simultaneously at every u>1/c. This also supplies an explicit bounded multiplicative wait between near-extremal terminal intervals.

The cofinal physical input has actual upstream-predicate and integer-kernel receipts. The lower-density asymptotic above is the mathematical consequence of the checked finite shell, with floor errors displayed explicitly. The full zero-liminf problem asks for arbitrarily small positive s.
