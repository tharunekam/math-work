# A ninth cross distance whenever a dense F25 parent has a repeated digit

At a conjugation-stable F25 place with Frobenius conjugation, suppose one normalized integral parent contains at least sixteen different residue digits and some digit contains at least two physical sites. Then the distances between *different* residue digits alone take at least nine distinct physical values. The points in a common digit may have any mutual physical distances. There is no equilateral restriction.

Choose one representative for each digit. If there were at most eight cross lengths, the complete sixteen- and seventeen-plus-site classifications place the whole representative set in one of the 136+26+5+1 triangular-lattice shapes of sizes 16 through 19. Larger distinct-digit supports already require at least nine lengths. Normalize the model by an actual unit edge in the representatives. This is a unit similarity in the original local chart, so residues remain distinct or equal as before. The Eisenstein basis used to describe the model is preserved up to conjugation; the place itself is stable under conjugation.

Let v be the representative of a doubled digit and p its other site. Every distance from p to the representatives other than v is a cross distance. For a model with eight squared lengths, choose three noncollinear centers among the other representatives. All three squared distances from p to those centers belong to the eight model values. Subtracting the three equations in pairs gives two nonsingular linear equations in the two real axial coordinates of p. For centers (x,y),(u,v), the coefficients are 2(u−x)+(v−y) and (u−x)+2(v−y); the right-hand side is the difference of the prescribed squared distances minus Q(x,y) plus Q(u,v), with Q(x,y)=x²+xy+y². Use rational Cramer's rule and verify the original quadratic equation to remove extraneous solutions.

For either seven-length model a further unknown eighth squared length may occur. Points whose squared distance to p is this one unknown value lie on a circle. The maximum numbers on any line or any circle in either model are four and six, respectively, as checked on all pairs and noncollinear triples of centers. After omitting v, fifteen centers remain. At least three noncollinear centers have their squared distances to p among the seven known lengths, since a union of one line and one circle covers at most ten. Enumerate every noncollinear triple in this case. After finding p, permit up to one new squared length on all the ordinary centers.

Write each candidate for p in primitive common-denominator coordinates (X/d,Y/d), d>0. The axial coefficients on the model basis are conjugation-fixed and integral at the place. Since they are rational, their reductions are defined only if 5 does not divide d. Membership in the same residue class as the distinguished site (a,b) requires X=ad and Y=bd modulo 5. Reject an existing physical site, then check the distances to every other representative. No candidate remains. This does not impose any upper bound on the omitted edge p-v.

| Representatives | Shapes | Distinguished sites | Anchor-length assignments | Candidates passing the digit filter before the final test |
|---:|---:|---:|---:|---:|
|16|136|2,176|5,717,252|4,823|
|17|26|442|226,304|327|
|18|5|90|46,080|69|
|19|1|19|9,728|15|

The table contains 2,727 distinguished sites in total. The previous receipt commit's subject misstated that total; its JSON counts are correct.

## Configurations with a few repetitions

Let the whole normalized set occupy s>=16 digits and have t extra sites beyond one representative per digit. For t<=3 all edges within a digit together number at most six (even the most concentrated partition), less than n=s+t. If there were only one rare length, every such within-digit distance would have to equal the Euclidean diameter D. A digit can contain at most three physical sites, since four planar points cannot be pairwise equidistant. D belongs to the deeper grade and cannot occur between different digits. Thus every cross length must occur at least n+1 times.

For each possible normalized digit support and placement of the t extra sites, count the maximum number of edges in one norm bank, with digit multiplicities. The twelve residue dihedral symmetries and 25 translations preserve the chosen unit bank. Any bank may be normalized to unit, so the maximum applies to all four. Adding one copy of a digit adds its ordinary norm neighbors and one edge to every previously added copy at that norm. Test every multiset of extras with at most two additions per digit. Whenever the maximum is strictly smaller than 3(n+1), a bank holds at most two abundant physical lengths. All four together would give at most eight cross lengths, contradicting the theorem above. This proves two rare distances without any equilateral restriction in all these ranges:

- one extra site, 16<=s<=24;
- two extra sites, 16<=s<=23;
- three extra sites, s=16 or 17.

At the excluded endpoints this argument does not assert a counterexample. Some banks reach their stated capacity. Run `node no-eight-hue-mate.mjs` for the full exact weighted maxima, attaining placements and physical extension counts. The finite computations have replayed; the assembled theorem is not yet certified in Lean.
