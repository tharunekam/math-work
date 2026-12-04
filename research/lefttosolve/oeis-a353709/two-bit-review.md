# A353709. Cross-row priority at fresh powers

These deductions use the exact numerical greedy order. They are handwritten results on the December 4 research claim. The exclusion of a permanently missing two-bit mask and the full surjectivity conjecture remain open here.

Write `supp(x)` for the bit positions of a natural number. Identify a bit position with its power of two when using addition or inequalities. Every three consecutive terms are pairwise bit-disjoint. Air-crypto's earlier submask lemma says every proper submask of a new term already occurred. Injectivity implies that the terms eventually exceed each fixed bound.

## The competitor three steps later

Let `x=a(t)` and let `b` be a power of two absent from all three of `a(t),a(t+1),a(t+2)`. Then

    a(t+3) ≤ x+b.

The integer `x+b` could not have appeared before `x`, since `x` is a proper submask. It differs from `x`. It also could not be either following term, since those terms lack `b`. Its two parts avoid the two blockers at time `t+3`, so it is a genuine unused competitor.

For any fixed `k` and any fixed residue class modulo three, infinitely many triples starting in that class cover all the low `k` bits. Otherwise, at every sufficiently late start `t` in the class, some low bit `b` is absent from the triple. As `x+b` sets a zero bit below `k`, it has the same quotient by `2^k` as `x`. The quotients of successive terms in this residue class would eventually be nonincreasing, contradicting injectivity.

## Exact behavior on entering a new bit

Let `t` be the first index with `a(t) ≥ H = 2^k`. Then `a(t)=H` since `H` is unused and disjoint from all earlier terms. Take `t≥3` and put `X=a(t−3), Y=a(t−2), Z=a(t−1)`. These three terms partition the low bits exactly:

    X OR Y OR Z = H−1.

Otherwise a missing low bit gives a competitor `X+b < H` at time `t`. The three parts are pairwise bit-disjoint.

Let `W=a(t+1)` and suppose `W<H`. Then `W` is a subset of `X OR Y` meeting both `X` and `Y`. Indeed, `W` avoids `Z`, and every submask of `X` or `Y` is already used. There is an exact test for the next term:

    a(t+2)=2H  if and only if  W=X OR Y.

In the forward direction apply the preceding three-term partition identity to the new record `2H`, whose preceding triple is `Z,H,W`. In the reverse direction, every allowed low candidate is a submask of `Z` and is used. Every candidate in `[H,2H)` is blocked by `H`, and `2H` is unused and admissible.

If that equality holds and `Z≠0`, write `b` for the least set bit of `Z`. Then

    a(t+3)=H+b.

All eligible candidates below `H` lie in `Z` and are used. The only previously used candidate in `[H,2H)` is `H`. The least positive additional mask disjoint from `W` is precisely `b`, and `2H` does not block it.

## Consequences for permanently missing masks

At all sufficiently late fresh powers, each flanking term `Z=a(t−1)` and `W=a(t+1)` separately intersects any fixed permanently missing mask `M`. Otherwise `M` is an unused eligible candidate after `(Z,H)` or `(H,W)`, while the actual next term exceeds `M`. The two flanks are themselves bit-disjoint. In particular, in the nonsurjective case `W<H` at all late fresh powers: if `W≥H`, the blocked interval `[H,2H)` makes the unused singleton `2H` the next choice, and it misses `M`.

A diagonal subsequence of fresh powers lets the two flanks stabilize on every fixed bit, giving disjoint sets of bit positions `P,Q`. Every permanently missing mask meets both `P` and `Q`. Thus every finite mask in the complement of either set occurs. This also explains a limitation: the hypothetical hereditary family of masks omitting at least one of two distinguished bits already satisfies this partition constraint.

If there are infinitely many fresh records of the form `H,W,2H` and there is any permanently missing mask, then **all permanently missing masks have a common bit**. The next term `H+b` must meet any fixed absentee, since it follows `2H` and their union blocks the absentee at the next selection. Apply this first to one absentee `M`. Passing to a subsequence makes `b` a fixed bit of its finite support. Apply the same necessary condition to every other absentee on this subsequence. In particular two disjoint missing edges forbid infinitely many such record gaps. For a three-vertex missing path, the common bit must be its center. The argument does not imply that such record gaps occur infinitely often.

## Actual competition for a missing edge and a missing path

For a missing pair of bits `u,v`, use `O,A,B` for terms containing neither, only `u`, and only `v`. Omit a finite prefix so no two successive terms have type `O`. Colored terms then alternate, since a repeated color cannot occur within distance two. Write a subscript for the base after removing the distinguished bits. Every four-term pattern `O_h,A,O,B_g` satisfies `g≤h`. At the final selection `h+v` is an unused admissible competitor by the lag-three argument. Interchanging the colors gives the second inequality.

Now let `u−v−w` be a path of permanently missing pairs. Use `V` for a center term, `D` for both leaves, and `E` for none. Between consecutive center terms, each adjacent pair entirely inside the gap must cover both leaves. Each leaf is spaced at least three apart. A gap of length three therefore has either the two leaves split between its internal terms or one `D` and one `E`. A gap of length four must have the internal word `E,D,E`. Any gap with at least four internal terms is impossible by inspecting two overlapping triples, which would require a repeated leaf at distance one. Terminal center gaps cannot be infinite for the same reason.

For a prefix of complete center gaps let `s` count split gaps, `d` count gaps with a joint leaf term, and `k` count length-four gaps. The counts of pure `u`, pure `w`, `D`, `V`, and `E` are respectively `s,s,d,s+d,d+k`, up to the fixed initial boundary. Each `D` needs its distinct earlier pure-`u` shadow. Each `V` needs its distinct earlier `E` shadow. Thus `d≤s+O(1)`, `s≤k+O(1)`, and `k≤d`. The cumulative count `d−k` of short combined gaps is bounded, so only finitely many occur. The two remaining gap types have uniformly bounded count discrepancy. Both leaf shadows are absent from only a bounded number of their respective used rows awaiting the combined variant. The neutral rows awaiting the center variant also have uniformly bounded cardinality. These bounds permit a finite number of permanent exceptions.

For a long gap written `V,E_h,D_g,E_j,V_z`, the lag-three comparison gives `z≤h`. The value of `g` also depends on the preceding gap. If it was long and ended with `E_l` before the displayed first `V`, then that newly used neutral row supplies both `l+u` and `l+w` at the selection of `D_g`. Thus `g+u+w≤l+min(u,w)`, in particular `g<l`. If the preceding gap was split and ended with a pure leaf on base `l`, adding the other leaf supplies the competitor `l+u+w`, which gives `g≤l`. At a late fresh power, the two flanking terms must separately hit both absent edges, so one is a center term and the other carries both leaves.

The strict comparison in consecutive long gaps compares a combined row with an earlier neutral row. It gives no upper bound on the two newly introduced neutral rows in the next long gap. The bounded count of outstanding shadows does not give a uniform bound on how many steps a particular row waits. Neither of these observations justifies iterating the strict inequality into infinite descent.
