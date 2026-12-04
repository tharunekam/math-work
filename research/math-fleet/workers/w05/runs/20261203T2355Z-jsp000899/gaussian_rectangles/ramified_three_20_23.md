# Twenty through twenty-three points in the Eisenstein plane

Let K=Q(√−3). Every set S of n points of K with no three collinear determines at least floor(n/2) distinct distances for n=20,21,22,23. This extends `ramified_three.md`, which proves the cases n=16,17,18,19. The additional input is the seven-site lemma in `../theory/seven-eisenstein-sites.md` (SHA-256 `4f9ed4161bc96b1146de5968c16750e68167094ee18e6a7a301457071baa457a`): seven points in general position in K determine at least five distances. Its proof uses Lan and Wei's 2013 classification of planar seven-point four-distance sets, the K5 classification, and an exact six-axis test of the five-vertex regular-hexagon seed.

For each even n, normalize at the ramified prime over three as in `ramified_three.md`. Any violation provides a largest residue class of size a≥ceil(n/3), the remaining b=n−a≥1 sites, and disjoint global within-class and cross-class squared-distance palettes of sizes E and O. Let k≤E be the number of internal lengths of this particular class. For a putative s-distance bound with E+O≤s, the incidence estimates in that note imply

\[
 b(a-s+E)\le aE,\qquad k+O\ge f(k)=k+\frac{ab}{b+2k}.
\]

For n=20 the violation budget is s=9. At a=7 the first inequality gives 13(E−2)≤7E, hence E≤4. At a=8 it gives 12(E−1)≤8E, hence E≤3. Both conflict with the seven-site lemma. At a=9 it gives 11E≤9E, impossible. For 10≤a≤15, k≥5, b∈[5,10] and f(5)≥10 because (20−b)b≥5(b+10) on this interval. The function increases for k≥5 since (b+10)²−2(20−b)b=3b²−20b+100>0. At a=16 or 17, k≥8 by the sixteen-site result and the values f(8) exceed nine. At a=18 or 19, k≥9 by the eighteen-site result and O≥1. These cover all largest classes. A twenty-one-site set contains twenty sites, proving the same lower bound ten.

For n=22 the violation budget is s=10. At a=8 the first inequality gives 14(E−2)≤8E and E≤4. At a=9 it gives 13(E−1)≤9E and E≤3. At a=10 it gives 12E≤10E. The seven-site lemma excludes these cases. For 11≤a≤15, k≥5 and b∈[7,11]. Here (22−b)b>5(b+10), so f(5)>10, and (b+10)²−2(22−b)b=3b²−24b+100>0 proves monotonicity. At a=16 or 17, k≥8 and f(8)>10. At a=18 or 19, k≥9 and f(9)>10; the derivative is positive beyond each stated lower bound. Finally a=20 or 21 would give k≥10 and O≥1. Thus a twenty-two-site set determines at least eleven distances, as does any twenty-three-site set by deletion.

## First remaining even size

For n=24 the assumption E+O≤11 forces a=8 or 9. Indeed a=10 forces 14(E−1)≤10E, or E≤3, and a=11 forces 13E≤11E. For 12≤a≤15 one has k≥5, b∈[9,12] and (24−b)b>6(b+10). Thus f(5)>11 and f increases for k≥5 since (b+10)²−2(24−b)b=3b²−28b+100>0. For 16≤a≤23, the preceding results give k≥floor(a/2), and a≥b. The majority inequality from `../theory/global-distance-criteria.md` consequently gives k+O≥12. This leaves the following two configurations.

- If a=8, the three classes have size eight. The inequality 16(E−3)≤8E gives E≤6, and the seven-site lemma gives E≥5. If E=6 then O≤5. For each block its eight internal pins give at least eight isosceles incidences, and its sixteen exterior pins give at least 48, saturating the 56 incidences allowed by the 28 base pairs. As in the eighteen-site proof, every site sees every within-class and every cross-class length, hence is incident to the diameter. Convexity and Altman's lower bound eliminate this case. For E=5 the same inequality forces O=6. For each eight-site class W, the internal equal-length incidence count must satisfy at most 24, since 16 exterior pins consume at least 32 of the total 56. There are eight units of slack above the unconditional internal lower bound sixteen.
- If a=9, the inequality 15(E−2)≤9E gives E≤5, hence E=5 and O=6. For each nine-site block its nine internal pins have eight targets each, producing at least 27 incidences, and its fifteen exterior pins have nine targets each and produce at least 45. These attain the entire capacity 72. Thus each of the nine internal pins sees all five within-class lengths, and all fifteen exterior pins see all six cross-class lengths to that block. The other two class sizes are (9,6) or (8,7).

Both remaining n=24 cases have five within-class and six cross-class squared lengths. The statements in this section are necessary conditions and leave n=24 open.
