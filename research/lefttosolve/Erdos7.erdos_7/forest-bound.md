# At least 41 mixed moduli are necessary

Use the digit box and weights w(m)=1/B(m) from `mixed-moduli.md`. Discard mixed classes of box probability zero. Every surviving class has probability exactly w(m). The events of two classes with coprime moduli depend on disjoint digit coordinates and hence are independent.

For any forest on some of the surviving moduli whose edges connect coprime pairs, the union probability is at most the sum of all surviving weights minus the sum of w(a)w(b) over the forest edges. Indeed, at a point belonging to t events, the induced forest on these t vertices has at most t−1 edges when t>0. Thus the sum of event indicators minus the sum of edge-intersection indicators majorizes the union indicator. Integrating proves the inequality.

Suppose that at most 40 mixed classes suffice. Let S be the sum of the 40 greatest mixed weights. The 41st greatest weight is u=1/96. If one of the 40 greatest moduli m is absent among the surviving events, the total of their weights is at most S−w(m)+u. This statement includes ties by fixing any ordering of tied moduli.

Start with no forced vertices. On the current forced vertices take a forest of coprime edges and denote its edge discount by d. Coverage requires S−d≥1. Every one of the top 40 moduli for which S−d−w(m)+u<1 must itself survive, since otherwise its omission and the discount for the already forced forest contradict coverage. Add those new forced vertices and repeat. Greedy maximum-weight spanning forests provide convenient exact discounts. The iterations have 0, 10, 11, 13, 18 and 21 forced vertices. The last bound is strictly below one, giving the contradiction.

Run `python3 check_forest_bound.py` for the exact rational bounds at each iteration. The finite list of weights and the bound for omitted larger moduli are checked by `check_mixed_weights.py`. This is a necessary condition on an odd distinct cover.
