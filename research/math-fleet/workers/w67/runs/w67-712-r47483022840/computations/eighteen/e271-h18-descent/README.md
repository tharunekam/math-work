# The E271/H18 deletion obstruction at eighteen points

Write F=E−H and G=E+F. A hole is a triple that is neither ordinary nor a directed fork. Degrees p,h count incident ordinary triples and holes. All counts and inequalities below apply to a putative eighteen-point E484/A113 model in the W67 signed frontier. Its H is 32 and F is 452. The ranks below use the completed F13≤160 bound and its descendants F14≤203, F15≤253, F16≤311, F17≤377.

## Obligatory fifteen-point and fourteen-point restrictions

The eighteen-point row and blank calculation in tree ff93666202c44128da5a850d19084a8ccf1ea770 gives at least four deletions with E404/F377. The E273 exclusions in e2f8d943da04b3508d38ea95a7323d8f23e18efc and the E272 bounds in e084db8ac20866a0d0b19bd42920f4baa720d754 imply E15≤272 and E272⇒H≥21 on every fifteen-set. The latter also gives 3E15−H15≤795. Summing over deletions shows 3E16−H16≤978. Every sixteen-set has at least 86 arcs, so it has E≤334 by the complete E335 arc cap 85. At E334 the preceding affine bound forces H≥24. Consequently G16≤644. Likewise G15≤524 with equality possible only at E271/H18.

A good seventeen-set has G=781. Each sixteen-point deletion contributes at most 644. Since 14·781−17·643=3, at least three deletions have G=644. From each such sixteen-set, 13·644−16·523=4 shows that at least four fifteen-subsets have E271/H18. Each fifteen-subset belongs to two of the sixteen-subsets in a fixed seventeen-set. Each fifteen-subset lies in at most three seventeen-subsets of the eighteen-set. The four good seventeen-sets therefore force at least eight distinct fifteen-sets with E271/H18.

Let S be one such fifteen-set. Any fourteen-subset has E≤218 by the unrestricted E219/H≥21 and E220/H≥24 census in e084db8ac20866a0d0b19bd42920f4baa720d754. An E218 fourteen-set with ≥61 arcs requires H≥18, using the full ≤30-blank theorem published at worker commit 6d58c295531b5a5bbdacd83be1ab723b939a19b1. Inside S at most one fourteen-set can have fewer than 61 arcs. This is the exceptional-vertex bound from e084db8ac20866a0d0b19bd42920f4baa720d754. A regular fourteen-deletion therefore has G≤419 unless it has E217/H14, when G=420. Any exceptional fourteen-deletion has G≤421. If all fourteen-deletions avoided E217/H14, their sum would be at most 14·419+421=6287, whereas the exact sum is 12·524=6288. Without an exceptional deletion at least three have E217/H14.

## Two thirteen-point alternatives

In any fourteen-set with E217/H14 the maximum thirteen-deletion has E=171. All thirteen-subsets of the original eighteen-set have ≥48 arcs, so the E172 exclusion through H14 with ≤30 blanks applies. The unrestricted hole minima of E173 and E174 exceed fourteen. The ordinary deletion sum is 11·217=2387, thus at least seven thirteen-deletions have E171.

Set g_i=p_i−46 and s_i=p_i−h_i−43. Both are nonnegative by E13≤171 and F13≤160, and both sum to seven. A point with g_i=s_i=0 has three holes and its deletion gives E171/H11. In the absence of such a point, the fourteen nonnegative integers g_i+s_i all equal one. Seven points have (p,h)=(46,2), and the other seven have (p,h)=(47,4). Their deletions give seven E171/H12 and seven E170/H10. This second alternative is open.

## Thirteen-point E171/H11

This case is considered on all orientations of the complete relevant ordinary twelve-point parents. At E133 the H≤11 roster contains 5,054 types. Exact H≤9 is impossible; H10 and H11 admit 21,767 labelled directions on these representatives. This H≤9 input follows the broad E133 replay be32f521a8cf8af19cc502ddbf1c75e3badefc36. All ordinary E134, E135, E136 representatives are checked without a hole prefilter. Of their 4,881, 89 and 4 representatives, respectively, only 48 E134 admit H≤11, giving 96 labelled directions at H10. No twelve-point system has more than 136 ordinary triples.

Every thirteen-point extension with E171/H11 has p_i−h_i≥36 because F=160 and F12≤124. For fixed old directions R, incoming I and outgoing O of the new point are disjoint. New fork pairs number sum(d_i : i in I)+choose(|O|,2). All remaining pairs must be ordinary except the 0 or 1 new hole demanded by the parent. The primary algorithm counts the uncovered old ordinary triples after removing new fork pairs, and requires the remaining hole pair to meet them all as an edge. The independent algorithm constructs the new ordinary link explicitly and tests every old ordinary triple against it. In both algorithms the final signed degree condition at each old i is its old signed degree plus eleven minus its number of incident new fork pairs minus twice its number of new hole pairs.

The E133 runs leave 2,888,241 pairs (I,O) after the signed-degree test and zero extensions. The E134 runs leave 5,275 and zero. Positive controls with one old ordinary triple give 86,016 and 3,072 marked extensions and the negative control gives zero. The directions are enumerated by an exact disjoint branch: when the chosen maximizing rows conflict on i→j and j→i, first forbid i→j, then require i→j and forbid its reverse. On conflict-free row maxima the engine fixes a complete row, respecting the fork-sum cap. Each orientation is counted once.

Only maximum twelve-deletion 132 remains. Its minimum ordinary degree is 39, and the sum of p−39 is 6. The signed lower bound gives h_i≤3+(p_i−39). If every point of degree 39 had h_i≤1, with r≤6 other points, the total point-hole incidence would be at most 13−r+3r+6≤31; its true total is 33. Thus some maximum twelve-deletion is E132/H8 or E132/H9. Neither the maximum-132 case nor the balanced fourteen-point alternative has been excluded here.

## Standalone A=73 strengthening at E272

Here only the fifteen-point E272/H19 or H20 case is considered. These ranks force maximum fourteen-deletion 218 and hence row bound six: a seven-row would give at most eight deletions with E≤218 and seven with E≤217, strictly short of 12·272. In the absence of a seven-row, write a_i=6−out_i. If b_i counts blank neighbours then the incident fork count satisfies
[
 f_i=A−35+\binom{a_i+1}{2}−5b_i+\sum_{j\in R_i\cup B_i} a_j.
]
This follows by summing out_j−1 over incoming j and adding choose(out_i,2). For A=73 we have b_i≥1 because b_i=0 would give f_i≥38 whereas p_i≥54 and f_i≤91−54=37. The count of E218 deletions is at least nine. Let x count those with H14≤17; then each of these has A14≤60, hence b_i=1, and h_i≥H−17. At these points p_i=54, so the displayed equation gives
[
 \sum_{j\in R_i\cup B_i}a_j=4−h_i−\binom{a_i+1}{2}.
]
The hole-incidence bound 3H≤15(H−15)+6−3(9−x) gives x≥6 for H19 and x≥2 for H20.

At H19 every exception has a_i≤1 and any point with a_j≥3 must point to all the exceptions. The two degree moments give sum(a)=17 and sum(a²)=65, hence some a_j≥4 and this source has outdegree≤2. At H20 each exception has a_i≤1 and any a_j≥2 must point to all of them. Now sum(a)=17 and sum(a²)=63. If all a≤4 then sum a(4−a)=5, but each summand belongs to {0,3,4}, so the sum cannot equal five. Thus a_j≥5 somewhere, giving outdegree≤1. Both contradictions are independent of eighteen-point embedding. The same conclusion at A≥74 follows from the preceding hole-incidence bound with x=0, since no fourteen-deletion has fewer than 61 arcs. For A=74 the exclusion of b=0 uses the fork equation, and for A≥75 the fourteen-arc cutoff holds directly.

## Stronger clone inequality for a required E271/H18 fifteen-set

Every fifteen-point template whose outgoing rows all have size at least two satisfies 3E−H≤795. For E≤271 this is 2E+F≤542+253. At E273/E274/E275 use the unrestricted hole minima 27/30/30. The remaining possible violations are E272/H19 or H20. They require fork count 164 or 163 and all row sizes at most six. If A≥73 apply the preceding cut. At A≤72 with 2≤d≤6, convexity bounds the fork count by ten size-six rows, one size-four row and four size-two rows: 160 forks. This proves the universal affine inequality in the stated minimum-outdegree domain.

Every fifteen-subset of our original eighteen-point template has minimum outdegree three. Replacing one of its points by a duplicate of another can decrease the outdegree of any retained point by at most one. The new copy retains at least two outgoing arcs, exactly as the old copy. Accordingly every one-point replacement of the E271/H18 subset also satisfies 3E−H≤795, and the original subset attains 795. This gives the full signed replacement inequality at coefficients 3 and −1, as well as the ordinary F-maximality inequality at coefficients 1 and −1.

## Roots for the remaining E132/H8 or H9 case

A twelve-point E132 with H=8 or H=9 has G=2E−H≥255. Since 9·255>12·191, some eleven-point deletion has G≥192. At E≤97 this is impossible by T11=E−2H≤90. At E98 it requires H≤4. The other possible levels are E99/H≤6, E100/H≤8, E101/H≤9, and E102/H≤9. The known E11 maximum is 102. If an H8 case has no eleven-deletion of G>192 then all have G=192 by 9·256=12·192. If all its G192 parents in addition belong to E99/H6 and E100/H8, each vertex has p≤33. Their total ordinary degree is 396, forcing p=33 everywhere. The common score 2p−h=64 then yields h=2 everywhere. The two unknown unmarked parent catalogues are E99/H6 and E100/H8; their other H levels and the remaining ordinary tiers have earlier finite work.

In this last regular case the eight holes form eight nodes of a cubic multigraph: each of the twelve original points is an edge between the two distinct holes containing it. No three parallel edges can occur because the corresponding two holes would coincide. Furthermore q_ij=c_ij−h_ij obeys q≤8 because the ten-point F=62+q≤70. Equality q=8 needs E74/H4, so h_ij=0. At q=7 the only possible ten-point levels are E73/H4, E74/H5, E75/H6. The middle level is empty; the other two remain possible. No regular-case census result is asserted here.

Run `node check.js` in this directory to regenerate both direct terminal receipts and the three toy controls. The tracked gzip files are the original twelve-point ordinary inputs. The Lean file contains the scalar deletion, moment and fork-cap implications. Its exact-source pinned checker receipt is tracked separately by the worker when available.
