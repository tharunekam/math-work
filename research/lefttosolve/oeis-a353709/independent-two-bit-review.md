# Independent review of the two-bit calculations

The lag-three bound, record partition, conditional lag-two test, and missing-path transition counts are valid in the forms specified below. Combining the lag-two test with the numerical successor bound rules out **every gap of length two after the appearance of 32**. This is an unconditional fact about the registered sequence. It does not settle the divisibility or surjectivity conjecture.

## Freshness and indexing

Let T(d) be the first index n for which a(n)≥2^d. It exists by injectivity. Except for the two prescribed seed values, the first crossing must equal 2^d, which is unused and disjoint from both blockers. The exceptional seeds 0,1 satisfy the same conclusion directly for T(0). For all d, every occurrence of a pure power is at its own first crossing, by injectivity. A new numerical maximum that does not cross a power-of-two threshold need not be a pure power.

1. The lag-three lemma needs no extra positivity assumption on X=a(t) if the new bit b is absent from all three terms at t,t+1,t+2. The supermask X+b cannot occur before X by finite-prefix heredity, differs from X, and differs from both intervening terms because they lack b. The blockers at t+3 are exactly the terms at t+1 and t+2. The quotient deduction holds independently on each of the three index classes. A bounded quotient on an infinite subsequence bounds its values, contradicting injectivity.
2. At t=T(d)≥3 put H=2^d and X=a(t−3), Y=a(t−2), Z=a(t−1). The three supports are disjoint and have union H−1. Otherwise adding a missing bit below H to X gives the smaller lag-three competitor. This proof also works at t=3, X=0.
3. For W=a(t+1)<H, disjointness from Z forces W to be a submask of X OR Y, and heredity forbids W being a submask of X alone or Y alone. The equivalence a(t+2)=2H if and only if W=X OR Y uses W<H throughout. In the forward direction t+2 is indeed the first crossing of 2H. In the reverse direction every eligible candidate below H is contained in Z and used; H blocks the entire interval [H,2H).
4. If W=X OR Y and Z>0, at t+3 the blockers are W and 2H. They allow only previously used submasks of Z below H. In [H,2H), only H has yet been used, and the least available positive remainder disjoint from W is the least set bit of Z. Therefore a(t+3)=H+lowbit(Z). At the stipulated t≥3, Z>0 follows already from injectivity and a(0)=0.

## An unconditional stronger conclusion about the gaps

At t=T(d)≥4, X and Y are both positive. For each set bit b of Y, X+b is an unused candidate for W. It is a proper supermask of X, so it was absent before X. Its support meets X and Y, which are disjoint and positive, so it equals neither. It also differs from Z and H and is disjoint from these two current blockers. Finally X+b is below H since it is a union of distinct positions below d. It follows that

    a(t+1) ≤ X+lowbit(Y) < H.

This proof of freshness differs from the lag-three proof: b occurs in Y here, so the positive X is needed to distinguish X+b from Y. At t=3, X=0 and the unconditional conclusion would be false: the next term after 4 is 8.

Now suppose T(d+1)=T(d)+2, with t=T(d)≥4. The lag-two characterization gives W=X OR Y=X+Y. Comparing with W≤X+lowbit(Y) yields Y=lowbit(Y), so a(t−2) is a pure power. If t≥6 then t−2≥4; applying the unconditional successor bound at this earlier pure power shows that the intervening term at t−1 is smaller than that power. No power-of-two threshold is crossed in between. Since first crossings visit powers in order, a(t−2)=2^(d−1) and T(d)−T(d−1)=2.

The finite base can be checked directly from the definition. Through index 12 the terms are

    0, 1, 2, 4, 8, 3, 16, 12, 32, 17, 6, 40, 64.

Thus T(5)=8 and T(6)=12. Single-step gaps are impossible when the earlier threshold is at index at least 4. A later gap of two would force the preceding gap of two, contradicting this finite base by descent. Equivalently, T(d+1)−T(d)≥3 for every d≥5. The conditional about infinitely many gaps of two in the reviewed note has an impossible premise for this actual sequence; it need not be retained as a route towards surjectivity. This conclusion gives no bound tending to infinity for the gaps.

A short Lean development could establish, in order, first-crossing equality, the three-blocker partition, the numerical successor bound, the lag-two equivalence, its backward propagation, and the finite base. The arithmetic involving X OR Y must invoke disjointness before replacing OR by addition. For the finite base, since the registered function uses a noncomputable infimum, a certificate via admissibility of each candidate and finite exclusion of smaller values is preferable to assuming decision by reduction of the entire registered function.

## Missing-edge and missing-path claims

For a permanently missing mask M, injectivity makes all sufficiently late choices greater than M. The two immediate predecessors of each such choice must meet M in their union. At a large fresh power H disjoint from M, this proves separately that the two flanks Z and W meet M by examining the selections after (Z,H) and (H,W). This does not require W<H. Disjointness of the flanks is valid at distance two. The diagonal limiting argument over countably many bit positions is sound and gives no independent acceptance or surjectivity claim.

For a missing edge the eventual absence of consecutive neutral terms makes successive colored letters lie at distance one or two; the memory-two condition then forces their colors to alternate. In the O_h,A,O,B_g comparison adding the missing second bit at the first neutral term gives a competitor for the fourth term, hence g≤h.

For two missing edges forming u−v−w, each adjacent pair avoiding center v must meet both leaves in the eventual tail. Since each leaf cannot repeat within three terms, a triple entirely between centers must be E,D,E. Four internal terms would impose joint leaves on two adjacent terms. Thus the listed gap types are exhaustive and the last-center case is impossible. With the note's convention that d includes long gaps, the prefix counts of individual leaves, joint leaves, center and neutral terms are s,s,d,s+d,d+k up to fixed boundary offsets. The shadow inequalities give d≤s+O(1), s≤k+O(1), k≤d; hence the cumulative number d−k of short combined gaps is bounded and eventually constant. The two conditional inequalities in a long gap each follow from a genuine lag-three competitor. They compare a joint row to an earlier neutral or pure-leaf row and give no infinite strict descent.

No unconditional elimination of a permanently missing edge, path, or larger mask was found in these deductions.
