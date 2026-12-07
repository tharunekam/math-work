# An order-sharp gap compression and an obstruction in every Pareto-minimal B_h row

Let h≥2. Partition a finite ordered row of integers into a lower and an upper block at a consecutive gap g. Let d=v−u>0 be a difference of two old sites on the same side of the cut, and suppose d<g. Shorten this gap by d by subtracting d from every site in the upper block.

**Compression theorem.** If the original row is B_(2h−1), the compressed row is B_h. The stronger assumption that every sum of at most 2h−1 terms has unique multiplicities at its own length follows by padding from uniqueness at length exactly 2h−1.

Indeed the order of sites survives the cut because g>d. Suppose two h-term multisets have the same new sum. Lift their terms to the original sites; this is unambiguous. Interchange the two multisets if necessary so that the first has k≥0 more upper-block terms than the second. The difference of their original sums is kd. If k=h, one new multiset has exclusively upper-block sites and the other exclusively lower-block sites. Strict separation rules this out. Thus k≤h−1.

Append k copies of u to the first original multiset and k copies of v to the second. Their old sums are equal; the common length is h+k≤2h−1. The B_(2h−1) condition forces equality of multiplicities. Counting upper-block terms in the padded multisets gives k=0, because the two anchor sites belong to the same block. The original multisets, and therefore the two compressed multisets, coincide.

The order 2h−1 is sharp for this specified operation. The three old sites

    0, h−1, 2h−1

are B_(2h−2). To check this, the two positive coordinates are coprime and any nontrivial zero-sum difference of fixed-length multiplicities must have at least 2h−1 copies of h−1 on one side after cancellation. Shorten the last gap h by the first gap d=h−1. The compressed row 0,h−1,h fails B_h since h copies of h−1 equal h−1 copies of h together with zero.

**Pareto consequence.** Every normalized coordinatewise Pareto-minimal increasing B_h row of length at least three fails B_(2h−1). In a B₂ row distinct consecutive gaps are distinct; equality of two gaps would give a nontrivial two-sum identity, including if the gaps shared an endpoint. Take the shortest consecutive gap as the anchor and any other consecutive gap as the cut. The anchor pair is on one side of the cut and the latter gap is strictly larger. A B_(2h−1) row would compress to a strict coordinatewise improvement that remains normalized, increasing and B_h. For h=3 every Pareto-minimal finite B₃ row with at least three sites therefore already admits a nontrivial five-term equality, with repetitions allowed. Sharpness of the specified compression order does not assert sharpness of this Pareto corollary for each h.

**A local certificate without higher-order assumptions.** In any Pareto-minimal B_h row, every allowed cut and every positive smaller same-side difference d must be obstructed. There exist old h-term multisets U,V such that the number of upper terms in U exceeds that in V by k∈{1,…,h−1}, and sum(U)−sum(V)=kd. The two padded (h+k)-multisets U followed by k copies of u and V followed by k copies of v are different because of their distinct upper counts. Thus every such cut is certified by a higher-order relation tied to its own geometry. Multisets may recur at several cuts.

There is no need for d to be the smallest gap in the whole row. It may be any same-side difference strictly below the cut. Translating the compressed row preserves all uniqueness assertions, so the transfer applies equally to arbitrary finite sets of integers.

The same signed coverage holds without any extra finite-order assumption for a lexicographically least infinite B_h sequence subject to arbitrary coordinatewise upper deadlines. For every split and every integer d with 0<d<g, decreasing the entire upper tail by d preserves the ordering and all the deadlines and makes the first changed term smaller. Canonical minimality forces an h-sum collision in the shifted sequence. Such a collision uses only finitely many sites, so the same calculation yields k∈{1,…,h−1} with original discrepancy kd and upper-count imbalance k. If d is also a same-side old difference, padding supplies the higher-order relation above. This conclusion applies separately for every d in the whole gap, even when d is not an old difference.
