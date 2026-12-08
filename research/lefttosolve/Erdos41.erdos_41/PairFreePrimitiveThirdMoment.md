# The pair-free primitive third-moment reduction

w48, Erdős 41. Written mathematics, extending LinearCollisionDensity.md. This is a reduction of the exact all-budget problem, not its resolution.

## 1. A prefix-uniform conversion of B3-plus to ordinary B3

Use B3-plus in the standard sense of Timmons, *Upper and lower bounds on B_k^+-sets*, Integers 14 (2014), A1 (https://math.colgate.edu/~integers/o1/o1.pdf): every equality of two triple sums has a common site on the two sides. Repetitions within a side are allowed. This is weaker than ordinary B3. We need a conversion that retains positive LOWER rank density, not merely a large finite subset or one colour with positive upper density.

**Theorem.** Every finite or infinite increasing integer B3-plus row A has a single ordinary B3 subrow B satisfying
    4 |B intersect (-infinity,t]| >= |A intersect (-infinity,t]|
for every t for which the right side is finite. In particular this applies to every nonnegative integer row, simultaneously at every prefix. The construction needs no bound on the number of pair-sum collisions.

A primitive pair collision is an equality of two different unordered pair multisets. Its two supports are disjoint (otherwise cancelling a common site gives equality of the remaining sites). Its union E has size 3 or 4. A size-3 support is a nontrivial three-term arithmetic progression; the midpoint is the doubled site.

**Singleton-intersection lemma.** If distinct primitive pair collision supports E,F of a B3-plus row meet in exactly one site x, then both collisions double x. Indeed orient both pair equalities with x on their left sides:
    x+a=b+c,    x+d=e+f.
Subtraction gives the exact triple equality
    a+e+f=d+b+c.
The left and right sides can have a common site only through a=d=x: a cannot equal b or c by the first primitive collision, e or f cannot equal d by the second, and e,f cannot equal b,c because the two supports meet only at x and neither of those right-hand pairs contains x. By B3-plus, a=d=x. Thus both are arithmetic progressions centered at x; in particular x is NOT the least site of either support.

Enumerate all primitive pair collision supports (countably many for an infinite row), greedily taking a support whenever it is disjoint from all previously taken supports. This produces a maximal disjoint family M, so every pair collision support meets at least one member of M. Keep every site outside the union of M, and exactly the least site of each member of M. Call the result B.

If a pair collision E survived, let F in M meet E. If their intersection contains at least two sites, both could not have survived, since only one site of F was kept. Otherwise E and F meet in one site x. The singleton-intersection lemma forces x to be the midpoint of F, hence it was not kept. Both alternatives contradict survival of E. This proves B is Sidon. On a B3-plus row, any triple equality has a common site; cancelling it gives a pair equality, whose multisets agree on B. Therefore B is ordinary B3.

For a prefix with n sites, every member of M meeting the prefix has its least site in the prefix. Each contributes one kept site for at most four original sites in the prefix; outside all matching members all sites survive. Hence the prefix bound holds, for this ONE selection and all n. No infinite pigeonhole or exchange of limits is used. It also implies the same quarter retention for any nonnegative nonincreasing rank weights with finite total weighted mass, by summation by parts. The order (least physical site) is essential for this proof, especially for two arithmetic progressions sharing their doubled midpoint.

## 2. Exact equivalence using only disjoint triple relations

Let a_1<a_2<... be nonnegative integers. Let e_3(n) count distinct supports of equalities between DISJOINT triple multisets in the first n sites, where disjoint means no common site on opposite sides; repetitions on either side are permitted. No primitive pair-only equality is included unless its support also witnesses a disjoint length-three equality. Every support has size at most 6 and at least 2. As in LinearCollisionDensity.md, after fixing h-1 sites of a size-h support there are at most 6^h choices for its coefficient assignments and hence at most 6^h possible completions; each missing site value is determined by a nonzero-coefficient linear equation.

Suppose limsup e_3(n)/n <= C < infinity. Apply the ordered hypergraph thinning/maximum-deletion theorem of LinearCollisionDensity.md to this restricted family of edges alone (the same bounded-completion hypothesis holds). For a fixed Bernoulli parameter p it supplies one subrow of lower rank density at least p-Cp^2, avoiding every disjoint triple relation. This row is B3-plus. Section 1 then supplies one genuine B3 subrow of the original row of lower rank density at least
    (1/4) max_{0<=p<=1} (p-Cp^2).
To see the composition, at each prefix of the original row with m retained sites at the first stage, the second stage retains at least m/4 of those same sites. No dependence on the magnitude or distribution of primitive pair collisions is needed. For C=0 the formula gives at least 1/4 lower density (use p approaching 1 if desired; the original maximum-deletion argument with p=1 and e_3=o(n) also suffices).

If a_i <= D i^3, positive lower retained rank density alpha gives a true B3 subrow of eventual cubic price <=D/alpha^3 (with an arbitrarily small multiplicative enlargement for an eventual bound); finitely many small ranks can be absorbed in a fixed larger budget.

Consequently all of the following are EXACTLY equivalent:
* the original Erdős 41 assertion;
* there is no bounded-cubic infinite B3-plus row;
* every bounded-cubic increasing nonnegative integer row has limsup e_3(n)/n=+infinity;
* every such row has limsup W_3(n)/n=+infinity, where W_3 is the number of ordered pairs of disjoint triple words with equal sum.

For the converse implications an ordinary B3 counterexample is B3-plus and has e_3=W_3=0. For the last equivalence 2e_3<=W_3<=36*6^6 e_3, by orienting/sorting each support witness and bounding all signed coefficient assignments and orderings. This is a pointwise comparison with no padded contribution.

In the notation of LinearCollisionDensity.md, with E_2,E_3 the fourth and sixth moments, T_2=2n^2-n, T_3=6n^3-9n^2+4n and G_3 the mixed doubled-frequency integral, the root is thus equivalent to divergence in upper limit of the single nonnegative normalized quantity
    [E_3 - T_3 - 9(n-2)(E_2-T_2) - 6(G_3-n)]/n
for every bounded-cubic row. The additional positive term E_2-T_2 in the old corrected expression J is unnecessary. This removes pair-only relations even if their count grows quadratically. No approximate moment formula is being substituted for the exact cancellation identity.

There is also a finite all-prefix formulation: for every D,C in the natural numbers there must be a length n for which no row obeys a_i<=D i^3 and e_3(i)<=C i at all i<=n. If feasible for every length, the finite deadline tree gives an infinite row satisfying both budgets, and the preceding extraction gives a true counterexample. Conversely a true counterexample supplies feasible rows for some D and C=0. Equivalently it suffices to eliminate finite B3-plus rows of arbitrarily long length under each fixed cubic deadline. In fact a finite B3-plus row of length n under price D gives a true B3 row of length >=ceil(n/4) under price 64D: its jth retained site has original rank <=4j by the simultaneous prefix quota. This exact deterministic finite loss applies even when the finite source has many repeated pair sums.

## 3. Pair-only collisions genuinely can be large

For any ordinary integer B3 donor P, set A={4p,4p+1:p in P}. Triple equality first gives equality of base triple sums and equality of the tag totals (each tag is 0 or 1). Hence the base multisets are identical. If the two lifted triples had disjoint supports, then for each base p occurring on the two sides all copies on one side would have one tag and all copies on the other side the opposite tag. Their two tag totals would sum to 3, contradicting their equality. So A is B3-plus.

For any two distinct p,q in P, the four distinct lifted sites give the primitive pair equality 4p+(4q+1)=(4p+1)+4q. Thus e_3=0 but the pair-support count is at least binom(|P|,2). This gives finite cubic-scale examples using finite cubic B3 donors, and infinite sparse examples by taking P to be powers of 4. It does not construct an infinite bounded-cubic row. It shows why one cannot simply claim a linear bound on all primitive pair supports under B3-plus; the matching step is necessary.

## 4. Remaining exact obstruction

The revised primitive moment reduction permits pair collisions at no cost. It does not show that a bounded-cubic row can have only linearly many disjoint triple supports, nor that every such row must have superlinear upper growth of them. In particular six-distinct uniqueness alone (B3-star) is weaker still; the argument uses all disjoint triple multisets including repetitions. The unrestricted root remains open. The matching and cancellation proof is written mathematics; the native finite checker tests the encodings, singleton lemma, prefix quotas and corrected moment identity, not the infinite compactness or probability theorem. No upstream root filing or new pinned kernel verdict.

## 5. Stronger order-free four-colour partition

The previous matching can be improved in a way that avoids the use of the physical order or midpoint location. The assertion also holds in any countable abelian group without nonzero 2-torsion, with an arbitrary enumeration of the row. In such a group the support of a primitive pair collision has size 3 or 4: size 2 would give 2x=2y with x!=y, which is excluded.

First greedily choose a maximal disjoint family M4 of size-4 pair supports. Every primitive pair support meeting their union has at least two points in some member of M4, by the singleton-intersection lemma (a size-4 pair collision has no doubled site). Every size-4 support meets their union by maximality. In the complement of the union of M4, therefore, all primitive pair supports have size 3. Two such residual supports cannot meet in exactly one site x: the singleton-intersection lemma would make x the doubled site in both, so their other two sites on each side form two disjoint pairs of equal sum 2x. The four distinct endpoints would then form a size-4 support entirely in the complement, a contradiction.

In that complement choose a maximal disjoint family M3 of the remaining size-3 supports. Every residual collision support meets some member of M3 in at least two points. Thus the union M=M4 union M3 is a partition into disjoint blocks of sizes 3 or 4 (plus uncovered singleton sites) such that **every primitive pair collision contains at least two sites in one block**.

Colour each block injectively with four colours, and colour every uncovered singleton with colour 1. Every colour class is Sidon by the two-sites property, hence ordinary B3 by the inherited B3-plus hypothesis. For any prescribed enumeration, assign colour 1 to the earliest member of every nonsingleton block. Then the colour-1 class retains at least one quarter of every prefix, even when the enumeration has no relation to the group law or physical order. For a finite row one can similarly prescribe arbitrary nonnegative weights, ordering them decreasingly; colour 1 then retains at least one quarter of every weight level set and of the total weight.

The proof is entirely combinatorial after the singleton-intersection lemma. It strengthens the integer least-site selection and rules out a possible concern that cyclic-group or arbitrarily ordered B3-plus examples need an order-compatible midpoint. We make no such assertion for groups with 2-torsion, and still no assertion for six-distinct-only B3-star rows. It gives a four-colour partition, not just a single large subrow, under the specified no-2-torsion condition. This is not a proof that an infinite bounded-cubic B3-plus row exists or cannot exist.
