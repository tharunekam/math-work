# Heavy-atom signatures in the weighted square-cover problem

Work in a generic support-minimal positive stationary K=8 counterexample with normalized threshold one, and in its fixed-signature closure. Each atom has mass at most one. Every marked row has outgoing mass at most one. Each side's first residual moment is below one third, so each face marginal is below one quarter. Marked predecessor signatures are nonempty and distinct. Eight times the selected middle mass of a same-side pair is at most three times the weighted mass of its distinguishing opposite marks.

Choose h>=2 cross-comparable heavy B atoms of masses s_i, where every pair satisfies s_i+s_j>1, s_i s_j>3 Z_B/4, and (8/3) min(s_i,s_j)>s_i+s_j. Suppose these atoms are all marked. These conditions hold for every collection of masses strictly greater than 3/5: for two such atoms the signatures on marked A are disjoint, any pair of owners forms an alternating square, and both possible A-middle faces cost more than their budgets. If either B atom were unmarked, its missing marked distinguishing mass would imply 8 min(s_i,s_j)<=3(2-min(s_i,s_j)), contradicting min(s_i,s_j)>6/11.

For any two A rows with opposite incidences on heavy B atoms i,j, fix all their incidences on the other B marks. If they agree on those other marks, their square cannot be covered. Either B middle would require at least 8 min(s_i,s_j) Hessian budget, exceeding the available 3(s_i+s_j). This statement applies to unmarked A rows too. Thus among A signatures with a fixed outside-H word, the heavy-bit strings in each constant-weight layer have Hamming distance at least four. The layer of weight t in a length-h cube has at most floor(C(h,t-1)/t) such strings for t>0 (count their disjoint shadows). Complementation gives floor(C(h,t+1)/(h-t)) for t<h.

In particular a marked A row sends to at most one heavy atom. For a fixed outside-H word there is at most one marked A row sending to one of them and at most one receiving all of them. If k_A and k_B are the marked counts, this gives k_A<=2^(k_B-h+1). Choose one marked A owner a_i for each heavy atom; the owners exist and are distinct. Their outside-H words L_i are distinct, giving h<=2^(k_B-h).

Give the outside-H positions their actual B masses as coordinate weights. For i!=j the selected middle on the owner square is i or j. Its distinguishing marked mass is exactly s_i+s_j+d(L_i,L_j). Therefore d(L_i,L_j)>=8 min(s_i,s_j)/3-s_i-s_j>0. Also the weighted outgoing word L_i has mass at most 1-s_i. For each outside coordinate where m owners send to it, its contribution to the sum of pair distances is its weight times m(h-m)<=floor(h^2/4) times its weight. This gives

    sum_(i<j) [8 min(s_i,s_j)/3-s_i-s_j] <= floor(h^2/4) p(B* outside H).

For h=2 or larger on a four-mark B side these bounds force h<=2. On a five-mark B side they force h<=3. They constrain generic counterexamples; the global weighted inequality is open.

## Threshold one half

Let H instead be the m marked B atoms above one half and put q=k_B-m. A chosen marked-A owner sends to exactly its own member of H. If two chosen owners have identical outside-H words, the Hessian bound becomes 8 min(s_i,s_j)<=3(s_i+s_j), so the larger mass is at least 5/3 times the smaller and strictly greater than 5/6. Three chosen owners cannot share a word: their largest mass would exceed (5/3)^2/2>1. Moreover at most one B atom of any signature exceeds 3/4. Indeed, given two, choose marked A owners; their alternating square has neither affordable A middle (marginal at most 1/4) nor affordable B middle (8 times the middle mass exceeds the maximum Hessian budget 6). Hence among the chosen heavy marked owners at most one word is duplicated.

There is at most one unmarked B atom above one half. Two would have disjoint marked A owners and would force a B middle by their product, although the distinguishing marked B weight would be at most 2-s_i-s_j<1. If such an unmarked atom exists, its owner is distinct from all the chosen heavy owners and cannot use any of their outside-H words: the distinguishing marked B mass on that square would be only s_j<=1. Writing u for the number of unmarked B atoms above one half, we obtain m+u<=2^q+1. If no atom exceeds 5/6, all words are distinct, so m+u<=2^q. Since each part has at least three marks in the generic reduction, at least one marked atom in each part has mass at most one half.

## Small constant-weight layers

For h=2 through 8, the maximum total number of distinct heavy-bit strings over all constant-weight layers at a fixed outside word is 3,4,6,8,14,24,42 respectively. The companion executable computes the maximum independently in each layer, supplies an attaining code, and bounds its search by greedy partitions into pairwise incompatible sets and the two shadow bounds. Run `node heavy-atom-code-layers.js` beside the JSON receipt.

## Both parts together

No selected face can consist entirely of atoms heavier than one half: at each of its vertices the other two weights exceed the marginal budget of one quarter when multiplied. Thus the orientation induced on the two heavy sets has no alternating square. Its same-side outgoing neighbourhoods are nested by inclusion, since incomparable neighbourhoods would give such a square.

At least one part has at most one marked atom heavier than one half. Otherwise two such marks on either side would send to at most one of the chosen opposite atoms; the four orientations would force an alternating cycle. Since either part has at most one unmarked atom above one half, at least one part has at most two atoms of any kind above one half. If A has at least three and B at least two, B has exactly one marked and one unmarked heavy atom. Its marked heavy vertex receives from all but at most one A heavy vertex. At least one of its senders is marked, so nestedness forces every marked A heavy vertex to send only to that B heavy vertex or to neither. In particular the unmarked B heavy vertex points to every marked A heavy vertex.

## Thresholds depending on the moments

Let H_A consist of marked A atoms with p_a^2>3 Z_A/4, and H_B of marked B atoms with p_b^2>3 Z_B/4. These sets use different thresholds. An alternating square across H_A,H_B has no available face: either B middle costs the product of the two A masses, which exceeds 3 Z_A/4, and either A middle costs more than 3 Z_B/4. Its induced orientation is acyclic: a shortest directed cycle of length greater than four in a complete bipartite orientation is shortened by the chord joining its first and fourth vertex. A source in any nonempty induced orientation sends to every selected opposite atom, so its marked outgoing capacity gives

    min(total mass of H_A, total mass of H_B) <= 1.

The same source argument applies to any two subsets of marked vertices whose same-side pair products exceed the corresponding opposite-centre marginal budgets. The one-element case for a side follows directly from the individual atom upper bound.
