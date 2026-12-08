# Elementary abelian order-nine subgroup with distinct fixed hosts is impossible

## Result

In the conditional regular ternary translation geometry on V=F3^7, every elementary abelian order-nine linear symmetry subgroup E fixes a single vector host H pointwise, and H is the fixed space of every nonidentity element of E. This is a strengthening of CYCLIC9-EXCLUDED.md (547a8ef6367d9c514e8f7e391338b5e24ded4b7d). No assertion is made about the remaining common-host case or the registered unrestricted existence question.

## 1. Common fixed line in the alternative case

Assume two nonidentity elements have distinct fixed hosts. For any z != 1, H=Fix(z) is a 3-dimensional vector host invariant under E by commutativity. If E fixes H pointwise, every nonidentity fixed space equals H. Otherwise there exists h whose restriction to H is nonidentity, hence a single Jordan block of size three by the local cyclic stabilizer theorem. The common fixed space L=Fix(E)=Fix(z) intersect Fix(h) has dimension one. Its projective direction is short: h permutes the four H shorts, so at least one is fixed and its unique fixed projective point is L.

The four cyclic subgroups of order three of E give four fixed hosts. Any two distinct cyclic subgroups generate E; thus their fixed hosts intersect exactly L and are distinct. In each host the four short directions consist of L and a full 3-orbit under E. Conversely a projective direction outside these four hosts has trivial stabilizer. Indeed a projective fixed point of a 3-element over F3 is fixed as a vector. Hence exactly 13 of the 112 shorts are in nonfree orbits, and the remaining 99 form eleven whole 9-orbits.

## 2. Complete seven-dimensional representation

Write E=<z,h>, and let R=F3[x,y]/(x^3,y^3), the group algebra of E via z=1+x and h=1+y. Regard the dual W=V* as an R-module with contragredient group action. Its quotient W/(xW+yW) is dual to the common fixed space of V, of dimension one. Indeed the annihilator of xW+yW is the intersection of the fixed spaces of z and h in V. Choose a vector in W lifting a basis of this one-dimensional quotient. It generates W as an R-module: the quotient by its generated submodule is equal to its product by the ideal (x,y), and the fifth power of that ideal is zero. Therefore W is isomorphic to R/I for an ideal I of dimension two.

The socle of R, annihilated by both x and y, is the line F3 x^2 y^2 (direct coefficient comparison in the nine monomial basis). Every nonzero ideal contains it: repeatedly multiply the ideal by (x,y) until obtaining its last nonzero product, which is contained in this socle. Since I has dimension two, the quotient I/F3 x^2 y^2 has dimension one. Both x and y act nilpotently on this quotient, hence annihilate it. If f is any second basis vector of I, both xf and yf belong to the socle. The monomial basis now forces f to be a linear combination of x^2 y, xy^2 and x^2 y^2. Thus I is the span of x^2 y^2 and a x^2 y+b xy^2, with (a,b) != (0,0).

All four projective choices of (a,b) are equivalent by a group-generator change. The swap of z and h exchanges x^2 y and xy^2. The replacement h -> zh, fixing z, replaces y by x+y+xy. Modulo degree four it fixes x^2 y and sends xy^2 to xy^2-x^2 y (because x^3=0 and 2=-1). These transformations are transitive on the four projective directions of the two-dimensional degree-three space. The socle is invariant. Hence it is sufficient to take I=(x^2 y), with basis of W
    1, y, y^2, x, xy, xy^2, x^2.
The matrices of z,h on W are multiplication by 1+x,1+y; on V the transpose matrices generate the same subgroup as the inverse transposes. This gives a single complete normal form for the alternative case, not merely an example.

## 3. Exhaustive cap obstruction

Generate the full projective orbits of the subgroup in this normal form. For two distinct normalized projective vectors p,q, the other two points of their projective line have representatives p+q and p-q, normalized to first nonzero coefficient 1. Recording their orbit labels together with those of p and q yields the exact forbidden sets of at most three labels. A union of orbits is a cap if and only if it contains no forbidden set. No additional geometry is assumed.

The projective orbit partition consists of one fixed point, sixteen 3-orbits and 116 9-orbits. The unique fixed point is L. Each of the four fixed hosts has four 3-orbits besides L; exactly three of those are compatible with L. All 81 combinations choosing one from each host satisfy the initial cap test. There are 63 9-orbits individually compatible with L. The four chosen 3-orbits reduce this to 57 candidate 9-orbits in 54 rosters and 60 in 27 rosters.

For every one of the 81 rosters, enumerate compatible sets of eleven free orbit labels. At each increasing-label branch the candidate list consists only of labels compatible with the roster, the current selection and the candidate's newly selected companion, using all singleton, pair and triple forbidden-set tests. Prune only when the number of candidates plus the chosen count is below eleven. The exact independent Python implementation constructs the projective orbit partition by generator BFS and uses integer masks for the candidate sets. All 81 rosters are excluded (no duplicate masks in this run); its node counts by depth are:
    81,3888,52526,210025,206276,45986,1837,2
The independent JavaScript implementation constructs the orbit partition by all nine group elements, uses a different integer encoding and label ordering, records all forbidden multiset permutations in a byte table, and performs increasing-label array search. It excludes all 81 rosters with 668300 reached nodes (different order/pruning traversal), with the identical orbit sizes, roster count and initial free-domain histogram. There is no deferred case.

Published executable source: abelian9_nontrivial.js at 05d0ecc1869c5ba0b2545ac092f55eb7342213e7 (blob d58f245ff9b0bc633c4d26573c59259c082faab4; exact source text read back). Run node abelian9_nontrivial.js. Its output is
    {"hist":{"1":1,"3":16,"9":116},"rosters":81,"free":63,"initHist":{"57":54,"60":27},"tested":81,"counts":[81,3888,53877,242881,269051,91447,7075,0,0,0,0,0],"total":668300}
The independently executed Python source and logs are preserved locally. The depth reached is a target-pruned search statistic, not a claim about the maximum size of a smaller cap.

Consequently the distinct-fixed-host case is impossible, and any elementary abelian order-nine linear stabilizer has one common fixed host. This is a conditional exact finite obstruction; no hosted signed case ranges changed, no Lean root proof or official acceptance is asserted.
