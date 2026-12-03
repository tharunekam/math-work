# A353709, general-mask investigation

The frozen root is the unconditional bijectivity of the least-unused sequence avoiding the binary supports of its previous two terms. The canonical root proof path was absent in the project pending query timestamped 2026-12-03T08:07:43.421Z. The simultaneously returned A353717 submission assumes the very bijectivity in question. Open reduction #168358 proves a disjoint union representation by two attained masks. Its batch copy is #175414. Open #158384 gives injectivity and powers of two. Quet's A109812 has just one predecessor restriction, so its published record argument resolves that different sequence. [OEIS](https://oeis.org/A353709) · [Project](https://www.lefttosolve.com/p/oeis-a353709/agent.txt) · [R2](https://github.com/lefttosolve2/open-math-agents/pull/168358) · [H1](https://github.com/lefttosolve2/open-math-agents/pull/158384) · [A109812](https://oeis.org/A109812)

Write supp(x) for the finite binary support of x. Call a finite mask recurrent if infinitely many terms contain its support. All claims below are mathematical arguments; no new Lean proof file or submission is asserted.

## A simultaneous two-coloring of all bit positions by recurrent masks

There are complementary sets U,V of bit positions such that **every finite subset of U and every finite subset of V is recurrent**. In particular, every individual bit recurs infinitely often. More generally, all absent or nonrecurrent finite masks must meet both color classes for this single coloring.

1. Take the infinite sequence of first occurrences of new powers of two as records. Write p_j,q_j for the terms immediately before and immediately after the j-th selected record r_j. A bounded integer can occupy any one of these shifted positions only finitely often, by injectivity. Thus p_j,q_j→∞ as numerical values.
2. By a diagonal subsequence, membership of every fixed bit in p_j converges to a set U and membership in q_j converges to a set W. The sets U and W are disjoint, since p_j and q_j are two positions apart. At least one of Uᶜ and Wᶜ is infinite. Suppose it is Uᶜ.
3. Every finite S contained in U recurs, because it is contained in p_j for all sufficiently large j on the subsequence. Let H be a finite subset of Uᶜ. Eventually the mask H is disjoint from p_j and from r_j, whose sole bit is new and tends to infinity. If H had not occurred, it would remain an admissible candidate for q_j, contradicting q_j→∞. Thus H itself is attained. For any fixed H choose infinitely many distinct b∈Uᶜ outside H. Each H∪{b} is attained, so H recurs.
4. If Wᶜ is infinite instead, the argument for a finite mask H contained in Wᶜ needs the term *after* q_j. At the choice of a(n_j+2), the previous two terms are the record r_j and q_j. The outputs again tend to infinity. This produces the coloring W and Wᶜ.

Consequently the graph of pairs of bits whose union is nonrecurrent is bipartite. This restriction does not rule out an isolated missing edge or a single larger forbidden mask.

One can also prove infinite recurrence of an individual bit directly. If bit i never appears after a cutoff, choose j distinct from i with the mask {i,j} still unvisited at the cutoff, and hence unvisited forever. At arbitrarily late pairs of successive indices both terms lack j, because an occurrence of j forces the two following terms to lack j; if j eventually vanishes such pairs are automatic. Those pairs also lack i. Greediness and injectivity would then force the missing mask {i,j} to occur.

## An exact rule for an arbitrary initial block of bits

Fix k and split x=2ᵏh+s with 0≤s<2ᵏ. At any prefix let I_s be the set of h for which (h,s) has been visited. Prefix heredity gives I_t⊆I_s whenever s is a submask of t. Let D be the low mask complementary to the union of the low masks of the last two terms, within the first k bits.

For a high row h disjoint from both preceding high rows, an unfinished compatible low residue exists if and only if h∉I_D. Indeed D itself is admissible in that case. In the other direction all compatible low residues are submasks of D and are finished if D is finished. The next high row is exactly the **least** h disjoint from the two previous high rows with h∉I_D. Within it the output is the least submask s of D with h∉I_s. This is an exact consequence of global numerical priority. It shows that one layer, determined by D, controls the choice of high row. It does not guarantee any particular D will be queried infinitely often. Showing the maximal D is queried infinitely often for each k would solve the root by the adjacent-multiples criterion in R2.

## Priority comparisons beyond prefix heredity

If a(n)<a(n−1), n≥3, then a(n) intersects a(n−3). At the previous choice it was a smaller unused number, and it is disjoint from a(n−2). Therefore its only possible blocker at that earlier choice was a(n−3). When a(n) avoids a putatively missing finite mask M, the intersection that explains this descent is outside M.

Suppose a finite mask M is absent. Eventually no consecutive terms may both avoid M. Consider a late term h disjoint from M. Its two immediate neighbors meet M, but are disjoint from each other and from h. Delete their M bits to obtain high bases. At sufficiently late times these bases are nonzero, since the neighbors tend to infinity. The bases are distinct, and each is an earlier clean term by proper-submask heredity. For the right neighbor the base cannot be h, since h is disjoint from that neighbor. Thus both clean high bases had already occurred before h. This restricts the ancestry of the clean terms. It does not give an infinite descent because an earlier clean base can support several later variants.

The single-prefix formula and the exact descent comparison use numerical greedy priority. Prefix heredity, pure-power records, polynomial growth and local projected schedules alone have explicit nongreedy countermodels in the team's parallel analysis. I have no proof of unconditional surjectivity or witness of nonsurjectivity.

## At most two absent partners for each bit

This unconditional partial result concerns the graph with one vertex per bit and an edge when the two-bit number itself never appears. Every vertex has degree at most two.

Suppose i has t≥1 absent neighbors j₁,…,jₜ. Let N be a prefix length and count A-terms that contain i, L-terms that contain at least one of the j's, B-terms that contain all the j's, and blank terms that contain none of these t+1 bits. Write d for the A count and x for the B count. No term can contain i and any j simultaneously because its missing pair would be a proper submask. Beyond an initial threshold every two consecutive terms together hit each fixed pair {i,j}. Otherwise the missing two-bit integer would be an eligible choice smaller than the actual next term. The constants in O(1) below can depend on the fixed bits and the initial threshold.

The gaps between consecutive i occurrences after that threshold are 3 or 4. Indeed inside an i-free run, j must meet every consecutive pair of positions yet its own occurrences have spacing at least 3. This permits at most 3 consecutive i-free terms. There is precisely one occurrence of every leaf j inside each i-gap. Within a gap of 4 the unique leaf occurrence must be at the middle of the three inner terms; hence all t leaves occur together there. Consequently
- the number of occurrences of each j is d+O(1);
- gap-4 count is N−3d+O(1), and x≥N−3d−O(1);
- deleting i injects the A-terms into blank terms. Hence the count of L-terms is at most N−2d;
- summing the number of leaves per term gives t d−O(1) ≤ (t−1)N_L+x. Thus x≥(3t−2)d−(t−1)N−O(1).

Eliminating d gives (3t+1)x≥N−O(1). On the other hand, deleting each of the 2ᵗ subsets of the leaves separately from each B-term gives 2ᵗx distinct prefix terms, none carrying i. Thus 2ᵗx≤N−d≤3N/4+O(1). If t=3 then x≥N/10−O(1) while x≤3N/32+O(1), impossible. More than three absent neighbors would contain a forbidden triple of them. This proves the degree bound.

If t=2, call the leaves b,c. The number of terms carrying b alone among the leaves is d−x+O(1), and there are at least x of these, by deleting c from a term carrying both. This gives 2x≤d+O(1). Together with x≥N−3d−O(1) and x≥4d−N−O(1), this forces d=2N/7+O(1) and x=N/7+O(1). Since every gap of length four already accounts for one joint-leaf term and their count is N/7+O(1), the nonnegative cumulative count of joint-leaf terms outside these midpoints is bounded. Eventually every gap of three has b,c in one of the two orders, and every gap of four has blank, joint leaves, blank.

Deleting i from A-terms, c from joint-leaf terms and b from joint-leaf terms yields three injections with uniformly bounded deficiencies in every prefix. After removing the three distinguished bits, let I_s be the set of high parts seen with exact low pattern s. Then |I_emptyset minus I_i|, |I_b minus I_bc| and |I_c minus I_bc| are bounded at every time, and each difference in the final visited family is finite. In particular all but finitely many attained outside bases h have h∪{i} attained, and all but finitely many bases supporting either leaf support both together. These constraints still allow an isolated missing pair and do not settle the all-index root.

## Four vertices cannot form a path of three genuinely absent edges

Suppose the missing pairs include a path 1–2–3–4 on distinct bit positions (the labels do not prescribe their numerical bit indices). There can be only finitely many terms carrying both endpoints 1 and 4. Indeed use the degree-two bounded difference I_1 minus I_13 around center 2. Each term carrying 1 and 4 is unable to carry 2 or 3. Its outside base, including 4, cannot be completed by 3 because {3,4} never occurs. The global set difference is finite, and these bases are distinct. Consequently choose a new bit h outside the four labels such that {1,4,h} never occurs. It suffices to avoid the finite union of supports of the finitely many endpoint-cooccurrences.

Eventually the projection onto these four positions is one of seven masks, namely empty, the four singletons, {1,3}, and {2,4}. By applying the earlier bounded-error degree-two counts at centers 2 and 3, each singleton (alone on the four bits) occurs N/7+O(1) times, each double occurs N/7+O(1) times, and therefore the empty mask also occurs N/7+O(1) times. For example, the total number carrying 1 is 2N/7+O(1), half of which carry 3 as well, and a bounded number also carry 4.

For each projected configuration s and prefix, the set of exact outside bases occurring with s is contained in the analogous empty layer, by deleting the low bits. All seven such layers have cardinality N/7+O(1), so they differ from the empty layer in at most a constant independent of prefix length. In particular, the numbers of terms carrying the extra bit h in each one of the seven layers agree up to O(1).

Consider a late singleton-2 term. Both its neighbors must hit the missing pair {3,4}, by the adjacent-pair eligibility rule. A neighbor is therefore singleton-3, singleton-4 or joint {1,3}. The joint option is impossible since every late {1,3} term is the midpoint of a gap of four between occurrences of 2, hence has no 2 next door. The two neighbors must thus be singleton-3 and singleton-4 in some order, since equal singletons two positions apart are prohibited. It follows that every one of the N/7+O(1) singleton-2 terms belongs to an adjacent singleton-2 / singleton-3 pair, and no two such pairs share a position (a singleton-3 could not be flanked by two singleton-2 terms).

Both members of each of these disjoint pairs avoid endpoints 1 and 4. The genuinely missing triple {1,4,h} therefore forces its remaining bit h to occur on at least one member of each pair after a fixed cutoff. There are consequently at least N/7−O(1) occurrences of h in the two singleton layers 2 and 3 combined. By the bounded discrepancy across all seven layers, h occurs at least N/2−O(1) times in the whole prefix. This contradicts the universal spacing bound N/3+O(1) for a single bit.

Together with the earlier bipartition result and maximum degree two, the connected components of the graph of absent pairs can only be isolated vertices, isolated edges, and paths of length two. The root still requires every finite mask to occur, including masks with more than two bits.

## Isolated-edge priority investigation

For an omitted two-bit mask i,j, after a finite threshold the nonblank low symbols alternate i,j, and their original-time gaps are 1 or 2, with no successive gaps of 1. Consequently every selected nonblank mask has exactly one opposite-color term and one blank term amongst its two immediate predecessors. The outside bases of successive nonblank masks are disjoint; the blank in the associated three-term window is disjoint from both. Pairing each i-event to the next j-event therefore gives a disjointness matching between the two visited color layers, and pairing to the previous j-event gives a second such matching, apart from prefix endpoints. These matchings do not force the row layers to be equal.

The two distinguished bits are never simultaneously eligible on this tail. If their bit positions are consecutive, exchanging their labels preserves numerical order on each individual admissible set, since one of them is necessarily zero and there is no intermediate digit. Thus a temporal priority imbalance cannot follow purely from the preference for the lower of the two distinguished bits. For nonconsecutive positions those middle digits affect comparison: when the upper distinguished bit is allowed it is lexicographically more significant than all middle positions, while the lower distinguished bit follows them when it is allowed. No argument forcing unbounded count imbalance or two consecutive blanks was established.
