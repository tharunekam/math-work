# Sharp upper bound for the most additional sites exposed by deleting k singleton-private rows

Fix an interval and any set of rows already held fixed. Let R be k remaining labels, each with one chosen class. Write U for the residual sites after removing all k rows. Let r≥1 be the minimum number of sites in U left uncovered over their simultaneous choices. The same argument applies at an extremum over all phases by conditioning on an assignment of the fixed rows. Assume any two classes from different labels meet in at most one point of U. For distinct primes this follows if the interval contains at most pq integers for every two labels p,q.

Consider a minimizing assignment in which each of the k rows has exactly one globally private site. Removing the rows exposes k private sites and at most binom(k,2) jointly owned sites: each jointly owned site consumes at least one different pair of labels. Thus
```
|U| − r ≤ K = k(k+1)/2.
```

**At equality and k≥3, there are at most two minimizing lifts in which all k rows are singleton-private.** This bound is independent of k.

Equality requires every pair of chosen rows to meet, at distinct sites, with no triple coincidence. Each chosen class has exactly k sites, its one private site and its k−1 joint sites. Write a_i for the number of k-site classes in partition i. If any a_i is zero there is no such lift.

Choose any one of the k-site classes at each label. Their union has at least k²−binom(k,2)=K sites by the first two terms of inclusion–exclusion and the pair-intersection upper bound. The minimum r gives the reverse inequality, so equality holds for *every* such tuple. For precision, a site belonging to d≥1 chosen classes contributes d−1 repetitions to the sum of class sizes and binom(d,2) intersecting pairs. Since all pairs together can contribute at most binom(k,2), equality requires every pair to meet and d≤2 everywhere. In particular each tuple really is a minimizing singleton-private assignment.

Fix one k-site class of color i. It must meet every k-site class of every other color. Within another color these intersections are distinct by partition disjointness. Between two different other colors a coincident intersection would create a forbidden triple in a choice of all k classes. Consequently
```
Σ_{j≠i} a_j ≤ k   for every i.
```
With all a_j≥1 and k≥3 there can be at most one extra class beyond one per color. Two extras in a single color violate an inequality for a different color, and extras in two distinct colors violate the inequality omitting a third color. The exact number of the specified lifts is ∏a_i, which is either 1 or 2. For k=2 the separate exact counting formula allows up to four.

## Sharp model

Take one designated k-site class per color except the first, which has two. Add one point for each pair of designated classes of distinct colors, and one additional private point for each of the two designated first-color classes. Each other residue is a singleton. The total is K+1 sites. Selecting d designated rows plus k−d arbitrary singleton classes covers at most
```
kd − binom(d,2) + k−d = K − binom(k−d,2).
```
Hence every assignment leaves at least one site. Either all-designated tuple attains one survivor with exactly one private site at each chosen row. These are exactly the two singleton-private minimizing lifts at maximal additional site count. There may be other minimizing assignments with different private-site counts.

## The forced number of minimizing completions when two lifts exist

For general r≥1, suppose this highest-defect fiber has two singleton-private minimizing lifts. They differ only in the doubled color. Fixing all other chosen classes from either lift leaves exactly r+1 residual sites: the r uncovered points and the released row's one private point. No two can be in the same class at the released row, since then fewer than r would survive. Thus there are exactly r+1 minimizing assignments along each of these coordinate lines. The line in the doubled color is shared by the two distinguished lifts. For each of the other k−1 rows, each lift generates r further assignments, and all these assignments are distinct by their coordinate vectors. In particular there are at least

    (2k−1)r + 1

minimizing assignments over all colors, although precisely two of them have all chosen rows singleton-private.

This lower bound is sharp in the abstract construction for every r. Add r−1 fresh sites that are singletons in all colors, in different classes from every earlier site of that color. A minimizing assignment must still cover K sites and therefore uses at least k−1 designated classes by the displayed estimate. All such assignments are precisely the counted coordinate lines. For r=1 the graph of all 2k minimizing states under one-row changes consists of two adjacent vertices of degree k, with k−1 separate leaves at each. In the model each leaf is obtained by moving one ordinary row onto the unchosen distinguished color's private site. Different-side leaves cannot be adjacent, since both their distinguished-label values and their altered ordinary-label values differ. In particular the explicit prime-row examples in the finite table below distinguish two all-singleton lifts from the full set of minimizing choices.

## Realizing this model with prime rows for every fixed k

This construction concerns the minimum after the ordinary sieve rows have been fixed. The numeric value of the unconstrained primorial extremum is not used.

Choose distinct positive integer coefficients A₁,…,A_(k−1), with A₀=0. For each l choose them so that the products (A_i−A_l)(A_j−A_l) are nonzero and mutually distinct over different unordered pairs i<j with i,j≠l. A finite list of nonzero polynomial inequalities suffices. For two different unordered pairs both avoiding l, some positive-index variable other than A_l occurs in just one of the two products. It has nonzero coefficient there. Hence none of the forbidden polynomial equalities is an identity. Positive integer choices are available.

Let q_i=P+A_i D be distinct primes with P,D in fixed positive intervals comparable to X, chosen with constants small enough that max q_i<X/2. The finite-complexity theorem of Green–Tao–Ziegler for affine forms gives such a tuple for every sufficiently large X. The linear parts are rationally nonproportional, and P≡1,D≡0 supplies local admissibility everywhere. We may assume D<P, making it invertible modulo each q_i. For i<j put
```
s_ij = (A_i+A_j)P + A_i A_j D.
```
Modulo q_l its difference from the designated class −A_l²D is (A_i−A_l)(A_j−A_l)D. It lies in the two required classes and all remaining values at that label are distinct.

Choose a fixed positive multiple T of the nonzero A_j. To make the second q₀-class TD mod P, introduce one additional site for each j>0:
```
s'_0j = s_0j + (T/A_j)q_j.
```
This preserves the designated q_j-class. At l>0, j≠l, the difference from −A_l²D is (A_j−A_l)(−A_l+T/A_j)D. As j varies, the coefficients of T are distinct and nonzero because l>0. Thus only finitely many values of T cause collisions with one another, previously chosen sites, or the designated class. At l=0 these new sites all occupy exactly TD; take T avoiding the finitely many other residue coefficients there. Finally add private sites UP and TD+VP with U,V fixed positive and chosen successively outside finitely many exceptional integers. At l>0 their varying slopes −A_l are nonzero; at l=0 they have the prescribed two distinct classes. Since these coefficients are fixed and the prime labels go to infinity, all integer inequalities in coefficient values persist after multiplication by D and reduction modulo q_l.

Multiply all sites by the product of primes through K+1. This preserves the prime-row table for large X, and gives a spare residue at every prime at most K+1. At every larger prime a spare exists by cardinality. The diameter is between constants times X (two distinct points of a designated class are at least one prime apart), and the labels themselves are comparable to X. A further positive dilation of order log X·log₃X/log₂X, chosen with small fixed constant, preserves the table at each q_i and makes the marked sites span the FGKMT height. Translate them into the corresponding interval.

Use François Brunel's established protected-set transfer to fill every other prime row through X and leave exactly these K+1 sites. The k reserved primes are all comparable to X and their number is fixed. The actual prime rows and the actual complete interval now have the sharp constrained model. For any other fixed positive r, add r−1 further marked sites of the form U_t P + V_t D. Choose the integer coefficients successively so that at each q_l their residue coefficients V_t−A_l U_t avoid all the finitely many previously used values. These sites are singletons in every partition. Enlarge the initial fixed primorial dilation through K+r to retain admissibility. The argument gives the sharp (2k−1)r+1 count on actual fixed-core intervals for all fixed k≥3 and r≥1.

All pairwise products of reserve primes exceed the number of sites in the full interval. This construction combines the standard affine-prime-pattern theorem and the prior protected-set result with the explicit incidence realization; it makes no assertion that the fixed ordinary rows optimize the full primorial wheel. [Green and Tao, *Linear equations in primes*](https://annals.math.princeton.edu/2010/171-3/p08). [Brunel, protected sets at the large-gap scale](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/couverture_par_echelles_687.tex#L8990).

## Finite prime-row tables

The four examples use k=3,4,5,6 and have 7, 11, 16, and 22 marked sites. In each table all prime labels are genuine, the marked set is admissible at every prime outside the specified row set, and the physical interval has fewer sites than the product of its two smallest prime labels. The tuple of classes was computed from its integer sites, separately from the construction. Direct enumeration checked 24,825,951 ordered choice patterns in total, counting one empty class at each row. The numbers of minimizing choices were 6, 8, 10, and 12, respectively; precisely two at each k own one private site per selected label. The file `verify-prime-row-examples.py` trial-divides each supplied label, checks the exact ordinary congruences and admissibility, and independently exhausts the maximizing choices by a certified upper-capacity pruning rule. The finite table contains the marked positions and reserve labels. The proof above supplies the separate existence statement for complete fixed rows on actual intervals.
