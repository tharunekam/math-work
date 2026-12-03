# Shortening partners, squarefree augmentation, and its limit

Paper proofs. No case of the remaining p=1, H≥3 root is eliminated by the statements below. The subset induction was suggested by the root worker. Its augmentation and localization consequences are separate from the restricted-addition theorem credited below.

## Bad partners form a squarefree-subset closure

Fix an optimum U of total d and cardinality q. Let T(d)={a∈S:f(d+a)≤q}. Then for every finite set F⊂T(d),

    f(d+sum F)≤q.

Induct on |F|. For cardinalities 0 and 1 this is the definition. Otherwise all the totals obtained by deleting one member a of F have shortest length at most q. Appending a gives a representation of the entire total of length at most q+1. If the actual minimum were q+1, every one of the appended representations would attain it, forcing the single optimal multiset to contain every a of F. Removing those distinct coins produces a representation of d of length q+1−|F|<q, a contradiction. If |F|>q+1 the asserted simultaneous inclusion already contradicts cardinality. This argument does not extend to multiplicities by just repeating the deletion argument: different occurrences of the same denomination force only one copy into the optimum.

## Augmentation by a given set

Let V be any finite set of denominations. It need not be disjoint from U as a multiset. If k=f(d+sum V)>q, there is a subset W⊂V of size k−q for which U+W is a shortest multiset. Indeed otherwise start by testing individual elements. If none augments U optimally, then every a∈V is a member of T(d): a failed candidate U+a of length q+1 cannot tie a genuinely different optimum, so its rank is at most q. The subset lemma contradicts k>q. Choose one successful a, replace U by U+a and V by V\{a}, and repeat. The total d+sum V and its rank k stay fixed. At each step the current optimum's length increases by one.

## Obstruction to infinite bad partners at q=2

Assume p=1, H>2, and the established bound on positive coin-difference multiplicities. Let G be the set of positive integers of either form c with c,2c∈S, or |s−c| with s,c,2c∈S and s≠c. For any b∈G, RANK_LOCALIZATION.md supplies a finite radius R with the property that if x,x+b∈A_2={n:f(n)≤2}, then dist(x,A_1)≤R.

If f(d)=2 and T(d) is infinite, no two finite subsets of T(d) have distinct sums differing by an element of G. Suppose sums of F and F' differ by such b, with F the smaller in total. For every finite E⊂T(d)\(F∪F'), both d+sum(F)+sum(E) and its translate by b belong to A_2, by the subset closure. Thus all d+sum F+sum E are within R of A_1=S∪{0}. This is impossible for an infinite remaining set of positive generators. Fix one member u>2R and use infinitely many different v from the others, comparing E={v} and E={u,v}. The approximating A_1 elements are eventually coins, and have a positive difference in the finite interval [u−2R,u+2R]. The lower endpoints tend to infinity. A fixed positive difference must occur infinitely often, contradicting the difference bound. This statement concerns just the displayed allowable differences. It does not assert all finite subset sums of T(d) are distinct or T(d) is finite.

## Common squarefree background for a finite family

The only external result in this paragraph is Hegyvári–Hennecart–Plagne, *A proof of two Erdős conjectures on restricted addition and further results*, Journal für die reine und angewandte Mathematik (2003), DOI https://doi.org/10.1515/crll.2003.055. Their restricted-addition theorem gives positive lower asymptotic density of sums of H distinct elements when the set is an asymptotic additive basis of exact order H. One may adjoin zero to convert the at-most-H convention to exactly H. Restricted tuples containing zero have at most H−1 positive coins and do not affect the construction in the gcd-one case. The same paper also proves positive upper asymptotic density of the unrestricted h-fold sumset implies positive upper asymptotic density of the restricted h-fold sumset. Upper asymptotic and upper Banach density are different notions.

Here the ordinary asymptotic order is exactly H by the definition of eventual limsup. The set of sums of H distinct denominations therefore has positive lower density, while A_{H−1} has upper Banach density zero. Given a finite family of fixed shortest multisets U_i, their translated exceptional sets {n:f(n+sum U_i)≠H} have upper Banach density zero. There are consequently arbitrarily large n outside all these exceptions and A_{H−1} which possess a representation by H distinct coins. This representation V is necessarily the unique shortest one. It can be chosen with all its coins exceeding any prescribed constant: for a fixed s, membership s∈R(n) at rank H requires n−s∈A_{H−1}; exclude finitely many more of those translates. For each i of rank q_i<H, the augmentation lemma then finds W_i⊂V of size H−q_i with U_i+W_i shortest. Each U_i may select a different W_i. The result does not yield the union of the U_i inside one optimum.

Another consequence of the external upper-density theorem is that for any d of rank q<H and each fixed r≥1, rT(d) has zero upper **asymptotic** density: its restricted r-fold sumset lies in A_q−d by the subset lemma, hence has upper asymptotic density zero. This controls unrestricted finite repetitions at the level of a density limit. It does not show every repeated sum lies in A_q and gives no uniform-in-r bound.

## Independent tail count

In the p=1 case, the number of denominations in [X/H,2X] tends to infinity. At each sufficiently large n∈[X,2X] one of the at most H optimal coins is at least X/H. Removing it leaves a member of A_{H−1}. If the displayed interval contained at most M coins for arbitrarily large X, [X,2X] would be covered by at most M translates of A_{H−1}. Each of those translates meets that interval in o(X) points uniformly in the translate, impossible for fixed M. Taking X near Y/2 gives (sum of denominations ≤Y)/Y→∞.

The ratio condition also makes squarefree subset sums of S cover every nonnegative integer, by the initial-segment interval criterion. Given any fixed b, the stronger preceding sum bound lets this property survive deletion of up to b sufficiently late denominations: for an undeleted coin c sufficiently late, its preceding denomination sum is at least (b+1)c and deletion of at most b smaller coins subtracts at most bc. Consequently the next coin is still at most one more than the sum of the retained predecessors. This does not imply that a single bad-partner subset T(d) has full or positive-density squarefree sums.

## Missing implication

A complete proof would have to force an obstruction to at least one preexisting rank q<H, or exclude a p=1 bounded-rank system by another argument. The subset induction at rank H is tautological. For rank 2 an infinite bad-partner set could avoid the particular signed differences in G. Finite sparse sumsets may encode large cubes at widely separated scales, so counting the number of subset sums alone does not contradict upper Banach density zero. The counts for triples with a fixed doubled step and for four-coin equalities at fixed translates remain in RANK_LOCALIZATION.md; we have no estimate uniform over every possible coin at the top rank.

### An explicit model illustrating the cube obstruction alone

One can impose positive difference multiplicity one and still have an infinite T⊂S with d+sum(F) a two-coin sum for *every* finite F⊂T and with f(d)=2. The following construction purposefully omits the root's global uniqueness, growth, and bounded-length requirements. It explains a specific limitation of arguments that use just the two-sum cube and isolated denominations.

Start with 0,1,3 as an auxiliary Sidon set (all unordered pair sums, allowing repetitions, are distinct). Put d=4=1+3. At stage n choose a new positive t_n, and for each F⊂{1,…,n} containing n add a fresh pair x_F,y_F with

    x_F+y_F = d+sum_{i∈F}t_i.

Choose t_n larger than twice the sum of all earlier t_i, so their subset totals stay distinct. The new positive numbers can be chosen beyond every old element while keeping the auxiliary set Sidon. For details, write K_F=d+sum_{i∈F\{n}}t_i. The constants K_F are pairwise distinct. None is an old coin (including 0), since each already has a two-coin representation, either 1+3 or the previously provided pair, while the old set containing zero is Sidon. Use independent real coordinates t=t_n and X_F=x_F, and set y_F=t+K_F−X_F. To avoid coincidences of distinct unordered pair sums, finitely many affine hyperplanes suffice; none is the whole variable space. Indeed if the coefficients of every X_F cancel across the two sums, either tagged terms that occur on both sides are identical and cancel, or one side consists of the full pair x_F,y_F. In the latter case its affine expression t+K_F can only be identically equal to t+K_G, requiring G=F, or to t+v with v an old element, which was excluded. The untagged cases are separated by the old Sidon condition and the coefficient of t. Individual coin distinctness is also imposed by proper hyperplanes, or checked by the same coordinates. There are arbitrarily large integer points outside all these hyperplanes in the open cone t/3<X_F< t/2: take an integral direction in that cone avoiding the finitely many nonzero linear normals, then a sufficiently large positive integer multiple; nonzero constant constraints need no avoidance. In particular all new coins exceed the old maximum.

After infinitely many stages discard the auxiliary zero to obtain S. It contains 1, so positive totals are representable. Since {0}∪S is Sidon, d is not a coin, has the unique length-two representation 1+3, and each d+sum(F) also has a unique shortest two-coin representation. Positive coin differences occur at most once, hence denomination gaps tend to infinity. Thus T={t_n:n≥1} is contained in the bad partners of the rank-two total d even though it is infinite and the difference condition is stronger than the one in the root. The construction gives no assertion about uniqueness at other totals. It is not a counterexample to the original theorem.

## Nonempty subset closure at arbitrary signed offsets

This strengthening was proposed by the root worker. Let d be an integer, q≥0 and T_q(d)={a∈S : d+a≥0 and f(d+a)≤q}. Suppose either d<0 or d≥0 and f(d)≥q. Then every nonempty finite F⊂T_q(d) satisfies

    f(d+sum F)≤q.

The total is nonnegative since each member is positive and each singleton total is nonnegative. Use the same deletion induction with singleton base cases. At a first failure of cardinality at least two, a single optimum of length q+1 would contain every member of F. If |F|>q+1 this is impossible directly. Otherwise deleting them gives a representation of the signed integer d by q+1−|F|<q coins, impossible if d is negative or has minimum length at least q. No conclusion for the empty set is intended.

In particular under p=1, H>2, for each fixed signed d with |d|∈G and either d<0 or f(d)≥2, the set T_2(d) is finite. Let R be the localization radius at q=2 and difference |d|. For any two distinct u,v∈T_2(d), u+v belongs to A_2 by definition and d+u+v belongs to A_2 by the nonempty-subset result. Their smaller total is u+v+min(0,d) and is within R of A_1. If every u∈T_2(d) is ≤R+|d| the claim follows. Otherwise fix u>R+|d|. For each other v choose w∈A_1 within R of the smaller total. Then w−v is positive and lies in the finite integer interval [u+min(0,d)−R,u+min(0,d)+R]. In particular w is a denomination. For each v this is a pair of denominations with distinct lower endpoint v; multiplicity at most two for each difference yields at most 2(2R+1) such v. This gives the explicit bound max(R+|d|,4R+3) for the number of partners at this fixed offset. For example 7=8−1∈G in the problem's confirmed prefix, and f(7)=3, so every sufficiently large coin a has f(a+7)≥3.
