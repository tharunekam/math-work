# Near-saturation rigidity of exact bipartite gap incidence

Written advance, not a Lean certificate or a root solution. Reuses PositiveDifferenceGraph.md, GapSchurMapRigidity.md, GapOverlapThreshold.md and the primitive quartic same-sign cancellation lemmas. The new content is a near-full *cross*-incidence inverse theorem, not the earlier single-set majority threshold, and a diameter-sensitive nonedge codegree inequality.

Let P be an ordinary integer B3 set of p>=16 points, H=diam(P), D=(P-P) minus {0}. Give Z adjacency u-v in D. For arbitrary p-point sets U,V (possibly overlapping), let e count ordered pairs (u,v) with u-v in D, and delta=1-e/p^2.

**Theorem.** If 0<=delta<=1/100, either (1) there is one oriented translate K=P+c or -P+c with |U minus K|, |V minus K|<=4 delta p, or (2) each of U,V contains >=(1-sqrt(delta))p points in an interval of diameter <=9H sqrt(delta).

If U is B3 and H<=D0 p^3, D0>=1, then delta<=1/(300D0)^2 forces (1), hence |U intersect V| >=(1-8delta)p. In particular there is a positive uniform cross-incidence deficit for disjoint p-point test sets when one is B3. Also this deficit holds for independently translated/reflected disjoint p-point subsets of any single B3 row: their intersection has size at most one.

## Exact geometry and diameter-sensitive codegree

The following local facts are included for a self-contained proof; the underlying rook geometry and exact alignment are not new. B3 implies B2 by padding. Each signed nonzero gap has unique endpoints. For distinct gaps a-b,c-d, their difference is in D iff a=c or b=d. Indeed if a-b-c+d=g-h, compare triples (a,d,h) and (b,c,g). In the absence of the two asserted agreements both a and d must equal g, while neither b nor c equals g; impossible by multiset equality. The reverse implication is immediate.

Thus the graph on neighbors of any point is the rook graph of ordered distinct pairs, with edges sharing one endpoint role. Every clique of at least three lies in a unique oriented translate of P: subtract one point and use that pairwise adjacent distinct rook cells all share a row or column. Two points lie in exactly two such translates, one of each orientation, by uniqueness of their gap. A point outside an oriented translate has at most two neighbors inside it: a third would force membership by unique triangle alignment.

The full common-neighbor graph of 0,t, t nonzero, has two types. If t=a-b in D, its vertices are a-z and z-b for z in P minus {a,b}; these form two disjoint cliques of p-2 vertices. If t not in D, every common neighbor x yields t=(a+b)-(c+d), where x=a-c and x-t=d-b. The pair multisets have disjoint supports, since a cancellation would give t in D or zero. Distinct primitive pair-pair records for t have disjoint positive supports and disjoint negative supports: cancel any shared same-role vertex and apply B3 to the remaining triples. Each record with distinct support sizes r,s in {1,2} contributes exactly the r*s points u-v with u positive and v negative. Different records share no same-role label. Hence the common-neighbor graph is a disjoint union of rook rectangles K1, K2, C4.

For t outside D union {0}, set C=|D intersect (t+D)|. The common-neighbor set is symmetric under x -> t-x and its sum is Ct/2. The rectangles imply each positive and negative endpoint occurs at most twice among its gap labels, including cases with repeated terms. Both endpoint multisets select C entries from the doubled multiset 2P. Complement both in 2P to obtain
    C|t|/2 <= (sum largest C entries of 2P)-(sum smallest C entries) <= H min(C,2p-C).
In particular
    C <= 4pH/(2H+|t|).
A nonadjacent pair with codegree (2-o(1))p must therefore be physically separated by o(H). At an adjacent shift the primitive condition fails, and the two-clique formula replaces the bound.

## Proof of the inverse theorem

Put M=delta p^2, alpha=sqrt(delta). A point is good if it misses <=alpha p cross-neighbors. On each side at most alpha p points are bad, by summing missing pairs; if M=0 all are good.

If two good points in U are adjacent, they have >=(1-2alpha)p common neighbors in V. The adjacent codegree classification yields one oriented translate K containing >=(1-2alpha)p/2 >=0.4p of them. Every point of U outside K misses at least 0.4p-2>=p/4 of these neighbors, so |U minus K|<=4M/p. Every point of V outside K then misses at least |U intersect K|-2>=p/2 neighbors in U, so |V minus K|<=2M/p. If an adjacent good pair is in V, interchange the two sets. This is (1).

Otherwise both good sets are independent. For any two distinct good points u,u' in U, their common neighbors W among the good points of V have size w>=(1-3alpha)p. The w gaps u-v, v in W, use distinct positive labels and distinct negative labels in P: a same-role repetition would make two vertices of W adjacent. The endpoint lists select w distinct elements of P. Complement both lists in P, giving
    |wu-sum_(v in W)v| <= H(p-w).
Likewise for u'. Subtract:
    w|u-u'| <= 2H(p-w).
This estimate holds for any two rows having an independent common-neighbor set W, without growth or density assumptions. Here it implies diameter <=6H alpha/(1-3alpha)<=9H alpha. The same proof applies to good V. This establishes (2).

If U is B3, any m>=0.9p points in an interval of diameter L yield binom(m+2,3) distinct integer triple sums in an interval of diameter 3L. For p>=16, L>=(binom(m+2,3)-1)/3>=p^3/30. Alternative (2) implies sqrt(delta)>=1/(270D0), impossible at delta<=1/(300D0)^2. Hence (1). If U and V arise from independently translated/reflected disjoint subsets of one B3 set, two common positions would give equal nonzero differences in disjoint subsets (same orientation) or two equal cross-pair sums (opposite orientation), contradicting B2. Their overlap is at most one, whereas (1) forces at least (1-8delta)p. This proves the stated uniform deficit.

## Research boundary

This constrains *near-full* singleton cross-gap recurrence, even if neither test row has dense internal common gaps. It is not a proof that arbitrary critical B3 rows have near-full cross incidence. Existing marked triple-sum recurrence gives positive densities of translated patterns, not the almost-complete singleton cross-gap matrix needed here. The continuum/Sidon countermodels and physical short-gap lower bound remain relevant. The result does not imply a bound on arbitrary surviving-gap complements.

The exact signed rook geometry and majority alignment are already in the branch; the arithmetic complement-sum inverse theorem is distinct relative to the inspected notes. Latest comparison found 196 intervening changes since e8515539, including GapSchurMapRigidity, LocalGapIntervalRecovery, SharpRainbowPairCodegrees, FixedDefectGapMatrices, MixedFourUniformStability and numerical work. No full-history novelty or kernel verification is claimed. No depth search repeated.

The initial in-memory exact regression passed 31 B3 rows, 3921 unordered triple checks, 33288 shift fibres (1628 adjacent, 31660 primitive), 38714 primitive records, 493116 rook checks, 33288 centroid and independent transport checks, and 13 near-full clique-alternative cases with 1183405 cross cells. The large examples use no-carry lifts of the prime-field moment curve; the independent transport is exercised on small fibres, not a constructed near-full independent example.
