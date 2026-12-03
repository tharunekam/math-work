# Global consequences in the bounded-basis branch

Paper arguments for MO 489584, 3 December 2026. No root proof or Lean check is claimed. Write R(n) for the unique minimum multiset and f(n) for its cardinality. Let B=2^k be the top of the initial binary prefix at the first departure. In the stabilized tail-gcd-one branch with bounded f, the previous argument gives an eventual maximum H≤k. The set A_{H−1}={n:f(n)≤H−1} has upper Banach density zero, and only finitely many n have f(n)>H. In particular no infinite arithmetic progression of positive step has rank everywhere at most q for any q<H.

## Robustness against moving finite deletions at order 2H

For each fixed m there is N_m such that for every n≥N_m and for every set F of at most m denominations, n has a representation with exactly 2H coins avoiding F. The bound N_m is independent of which denominations are deleted. In fact n has an unbounded number of pairwise support-disjoint such representations as n tends to infinity.

For an integer x between n/3 and 2n/3, require both x and n−x to have rank H. Both are large, and the failed choices belong to A_{H−1} or its reflection about n/2. At a rank-H total u, a coin s can occur only when u−s belongs to A_{H−1}. Thus to avoid F in both R(x) and R(n−x) we must further avoid at most 2m translates or reflected translates of A_{H−1}. Every one of these sets excludes o(n) choices, uniformly even for shifts depending on n. There are at least n/3−O(1) possible x, so the two optima can be concatenated. To build L pairwise support-disjoint representations greedily, use the result with m=2HL to delete the support of all previously chosen representations.

Even without the disjointness requirement there are at least c_H n distinct representations obtained this way for all sufficiently large n: a multiset of size 2H has at most binom(2H,H) ordered choices for its first H entries as a submultiset, and hence can account for at most that many x. The construction does allow a denomination to be repeated inside one of the constructed representations. The order 2H matters: an order-H representation can be unique and destroyed by deleting a single moving denomination.

## Transport of a nonoptimal binary mask

If U is a nonoptimal multiset containing exactly one b, and 2b is also a coin, then the multiset U' obtained by replacing b by 2b is nonoptimal. Its sum is sum(U)+b. Append b to a shortest representation of sum(U). This gives at most |U| coins and contains b, whereas U' has |U| coins and omits b. UniqueSSR settles the equal-length case.

Consequently, for any actual coin a≥B and any set T of q<H distinct powers strictly below B, the multiset consisting of a and T is shortest. For if it were nonoptimal, transport the distinct powers upwards, one free position at a time, starting with the highest, to reach q consecutive bit positions terminating at the highest bit of T. Let Q be the least resulting power. Then f(a+(2^q−1)Q)≤q. At earlier a+tQ with 0≤t<2^q−1 use a and the Q-scaled binary digits of t to get length at most q. At a first later failure indexed by t≥2^q, every one of the q+1 denominations Q,2Q,…,2^q Q must belong to the same (q+1)-term optimum by looking at the previous index t−2^i. Their sum is (2^{q+1}−1)Q, which is less than a+tQ because a≥B≥2^q Q. Thus the entire progression would have rank at most q, a contradiction. The case q=0 is immediate. This transport proof and the independent forward-ray proof in ../resume-departure/RANK_STEP.md give the same protection result.

## A link of arbitrary large optima, and a binary carry rule

Use the more general single-step result in ../resume-departure/RANK_STEP.md. Whenever q=f(x)<H, x≥B, b is a binary power absent from R(x), and 2^q b≤B, it gives R(x+b)=R(x) together with b.

Let x≥B have rank r≤H. Choose a set T of at most H−r distinct binary powers absent from R(x), each at most 2^{k−r}. Append them in decreasing order. Before appending the (i+1)st term, with i starting at zero, the current rank is r+i<H, and this term is at most 2^{k−r−i}. Hence its product with 2^{r+i} is at most B. The single-step result applies successively. This proves that R(x) together with T is the unique shortest representation without any local plateau condition, and allows repeated denominations in the original R(x).

For every sufficiently large n, write q=f(n). Suppose q<H or 1 occurs in R(n). Let the initial binary denominations present in R(n) form a trailing block 1,2,…,2^{j−1}, with j=0 when 1 is absent. Each occurs at most once because its double is available. Remove these j entries. Their sum is 2^j−1, the remaining total x is ≥B if n is sufficiently large, and r=q−j is positive. Also r<H, even when q=H, because then j≥1. The power 2^j is absent: otherwise the block had not ended. A late optimum cannot consist solely of these j terms, because their total is ≤2^H−1≤B−1. Finally 2^r 2^j=2^q≤B. The single-step result shows that R(n+1) is obtained by carrying this block into one coin 2^j. Thus the only unit increments at which the large-denomination part can change are the steps out of rank H with 1 absent.

The same argument works for any binary step Q satisfying Q·2^H≤B. The block being carried starts at Q, and the single-step inequality for its replacement is Q·2^{q−j}·2^j≤B. Consequently, if all the set bits of d are at values at most 2^{k−H} and f(x)+wt(d)≤H, adding d to a sufficiently large x performs ordinary binary carries within R(x). Apply the steps of d consecutively; before each step the current rank is at most the starting rank plus the number of steps already performed, thus below H. When a carry would produce a bit at B, the input rank would need to be at least H when the leading step is maximal, or the inequality is even stronger. In all cases the argument only uses coins through B and never introduces a larger one.

In particular every sufficiently late coin y satisfies

    f(y−d) ≥ H+1−wt(d)

for every such fixed positive d. Otherwise the carry computation from y−d to y could not produce the new singleton y: positivity ensures that every previous coin was smaller than y, and the only newly produced values are at most B. At equality the optimum for y−d contains none of the set bits of d. If an occurring bit Q were added first, its carry would use no extra slot. The remaining wt(d)−1 additions could then all be performed within the H-slot bound (with the wt(d)=1 case using the carry even at rank H). The result again could not be the singleton y.

In particular f(y−1)=H and R(y−1) omits 1. Deleting the single coin 1 from the whole system therefore still gives an asymptotic basis of order at most 2H−1. If R(n) contains 1 for a large n, it also contains a coin y large enough for the preceding result, since the rank is bounded by H. Replace y and 1 by R(y−1) together with the coin 2. This is a 1-free representation of n of length at most H+(H−2)+1=2H−1. The special target y+1 always has such a representation of length H+1.

## Removing 1 in the first open height H=3

Put A={0}∪(S without 1), using zero to pad a representation to two or three summands. All sufficiently large n belong to 3A or to 1+2A, since the unique shortest representation has at most three terms and uses 1 at most once. The overlap of these two sets contains, up to finite initial exceptions, only numbers of the form 1+y for y a coin. Indeed take u∈2A large and outside S. Its shortest representation has two terms and omits 1 by uniqueness. The forward-ray lemma above forces R(u+1)=R(u) together with 1, of length three. Any representation in 3A is then impossible. In particular, for the overwhelming majority of distinct two-term totals from A, their successors are precisely holes of 3A. The number of possible exceptional overlapping locations up to X is O(S(X)+1).

There is also a bound counting summands instead of locations. Write M=|S∩[1,X]|. Up to a constant depending on the system, there are O((M+1)^2) solutions by unordered multisets to

    a+b+c = 1+u+v ≤ X,     a,b,c,u,v ∈ S without 1.

Only u+v=y∈S can contribute once the total is large, by the previous paragraph. Summing the number of unordered pairs (u,v) over all coin totals y≤X gives O(M): for fixed u, each solution is a coin pair v<v+u at difference u, and the difference multiplicity is at most two. For a fixed such y, R(y+1) consists of y and 1. In particular y+1 has no two-term representation by positive coins other than 1. Fix a∈S without 1 in the sought triple. If y+1−a is a coin other than 1, then a and that coin would contradict this two-term assertion. If it equals 1 or is nonpositive there are no b,c. Otherwise y+1−a is a noncoin and has at most one unordered pair representation by uniqueness. Hence each y has O(M) admissible triples. Multiplication of the two bounds proves the estimate. The same proof for a fixed step Q works when Q,2Q,4Q are available and that step is omitted from the variable coins.

The possible overlaps y+1 have not been excluded. A proof that there are none would be stronger than the intrinsically sparse overlap just proved.

## What these arguments leave open

The carry rule permits a whole interval at rank H with no 1 in any optimum, as required by the tail-gcd-one analysis. The disjoint representations use 2H slots and cannot be substituted for H-slot competitors. In particular, if a large coin y has y+1 equal to a sum of three coins all greater than 1, that three-term representation already shortens to y+1 represented by the two coins y and 1. Appending a common multiset keeps the three-term side nonoptimal; its existence is not a two-against-two contradiction. An exclusion for configurations with two terms on one side cannot simply be imported for arbitrary multiset sizes. These results do not settle the tail-gcd-one case H≥3 or the registered theorem.
