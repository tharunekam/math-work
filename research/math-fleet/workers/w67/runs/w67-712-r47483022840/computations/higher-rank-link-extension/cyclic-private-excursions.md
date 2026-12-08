# Exact private-witness enumeration and single-edge edit cost, all ranks

W67 generation 7, independent cyclic lower-construction strand. Extends cyclic-private-witness.md at d15bef274. This is an exact fixed-model structural result, not a new global density bound.

Write m=r-1, q=k-1, t=q-m=k-r. Fix a missing physical r-set E with its unique strict-prefix start j. Its occupied window W consists of m colours. Write the outside colours in order j+m,...,j+q-1. All fibres have positive integer sizes.

## Characterization

A private k-set T containing E means that E is its only missing r-subset. If any extra vertex of T lies inside W, replacing a last-offset vertex of E by that extra vertex yields another missing r-set (the inside-swap proof in cyclic-private-witness.md). Thus all t extra vertices lie outside W. Write their counts b_0,...,b_{t-1}, summing to t.

A start inside W other than j cannot produce a missing subset, by the original strict-prefix subtraction argument. Start j yields only E. For an outside start h, a missing subset exists exactly when every one of its first m prefixes in T contains at least s+1 vertices for prefix length s. Necessity is immediate; sufficiency follows by taking the first r vertices in colour order in that m-window, with arbitrary order within each colour. This preserves each required prefix lower bound since s+1<=r.

Use the outside walk with increments b_h-1 and total zero. A start h is forbidden (produces another missing subset) iff its first min(m,t-h) partial sums are all strictly positive. If it reaches the end of the outside segment before m steps while still strictly positive, the remaining prefix sums stay positive after wrapping to j, since E itself has strictly positive prefix increments. If it does not wrap, the assertion is exactly the strict-prefix condition. Consequently a private T requires each outside up-step to return to its starting height within m steps and before or at the end. Downward steps are at most one, so the first nonpositive relative height is exactly zero.

This is equivalent to the outside walk being nonnegative with every primitive excursion (segment between consecutive visits to height zero) of length at most m, counting a zero step as a length-one excursion. Indeed, a negative prefix implies a negative global minimum; the last visit to that minimum gives a strictly positive suffix to the final height zero and violates the return condition. In a nonnegative walk every positive step returns at latest at the end of its primitive excursion. Conversely any primitive excursion longer than m violates the condition at its start. Thus the description is necessary and sufficient, independent of the occupancy of E. In particular b_0>=1 for every private T, and all-ones is just one possible outside pattern.

## Exact counting

For arbitrary fibre sizes N_h on the outside segment, sum product_h choose(N_h,b_h) over the bounded-excursion walks above. This counts physical private witnesses without multiplicity. For common fibre size L, define U_0=1 and
    U_t = sum_{l=1}^{min(m,t)} w_l U_{t-l},
    w_1=L, w_l=choose((l-1)L,l)/(l-1) for 2<=l<=m.
Indeed a primitive excursion of length l>=2 has last count zero, and its first l-1 counts form a strict-prefix pattern of l vertices on l-1 slots. Each physical l-subset of the equal fibres on these slots has a unique positive cyclic cut by the integer cycle lemma (rotate the slot counts, total increment +1). Identify vertices by a common label set of size L so rotation preserves physical subsets. Exactly one of the l-1 rotations is strict; no orbit can be shorter because the total increment is 1. This proves the stated integer quotient. The length-one weight is L. Decomposition into consecutive excursions is unique, and disjoint colour blocks give independent physical choices, proving the recurrence. For t=2 this gives L^2+choose(L,2), not just L^2 canonical private witnesses. In the simplex t=1 it recovers the earlier exact count.

## Sharp cost of inserting precisely one missing edge

For equal positive fibre sizes L, suppose the only added edge is E. There are L canonical private witnesses pairwise intersecting exactly in E: label each outside fibre 1,...,L and use the same label in every outside colour. Any old r-edge lies in at most one of these witnesses, since their pairwise intersection is E itself and E is not old. Therefore at least L deletions are necessary for a K_k^r-free edit inserting E.

They also suffice. Fix a vertex v in E and delete the L edges (E minus v) union {x}, for every vertex x of the first outside colour. These are distinct old edges because each occurs in a canonical private witness whose unique missing edge is E. Every private witness contains at least one x in that first colour by the nonnegative-walk characterization, and hence contains a deleted edge. A new clique after a single insertion would have to contain E and have been private originally; all such witnesses are destroyed. Thus the minimum deletion count is exactly L, at every k>r>2. In particular inserting precisely one missing edge cannot increase the total number of edges; if L>1 it strictly decreases it. For unequal sizes the same argument gives lower bound min_h N_h (disjoint canonical choices) and upper bound N_0; these coincide if the first outside fibre is smallest. Multiple simultaneous insertions can create cliques with multiple originally missing edges; no sufficiency claim for that problem is made.

## Regression

The companion JS checks direct prefix windows against the bounded-excursion condition, independently enumerates physical missing suboccupancies in small cases, verifies inside-extra obstructions, tests primitive weight quotients and recurrence at five clone sizes. The finite computation corroborates the general proof but is not a Lean verdict. Root IN_PROGRESS.
