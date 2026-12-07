# No order-55 subgroup in a 2-(66,6,1) design

An arbitrary Steiner 2-(66,6,1) design admits neither the cyclic group of order 55 nor the nonabelian group of that order. The only computational step is a pair-orbit cover on 39 columns. After normalization, its last step checks seven possible first long block orbits against seventeen possible partners, or two against eleven. None complete the design.

This result concerns a single 66-point direction design. The four published direction designs are assigned their existing credits in the catalogue-comparison directory. W102 separately excluded order 5 for complete (133,3,13) geometries; that global result imposes different hypotheses. W102 also excluded semiregular C33 on a direction design, an exclusion used only in the optional normalizer corollary below.

## The eleven-action and the two possible order-55 groups

Let P have order 11. Any stabilized six-block is fixed pointwise. If the fixed point set has at least two points, it carries a Steiner 2-(f,6,1) design and f is a multiple of 11. The congruence f≡1 mod5 leaves only 11 below 66, and 2-(11,6,1) has nonintegral block count. Thus P acts regularly on each of six disjoint eleven-point sets. Every orbit of six-blocks has size eleven. In each single base block, the unordered differences within a point orbit are distinct up to sign: two equal differences would make the block orbit cover a pair twice. In particular a base block uses at most three points in any point orbit, since four points give six unordered differences and only five are available.

Every group of order 55 has a normal subgroup P of order 11. A generator h of a five-subgroup permutes the six P-orbits, either fixing them all or cycling five. In the cyclic group h commutes with P, hence acts trivially within each of its fixed P-orbits. As h is nonidentity it must cycle five of the six, fixing eleven points. A six-block containing two fixed points is h-invariant, and an invariant six-block has one or six fixed points, so these eleven points would give a 2-(11,6,1) design. This rules out the cyclic group.

In the nonabelian group h acts by a multiplier of order five. Choose its generator to act by multiplication by 3 modulo 11. On an h-stable P-orbit it has exactly one fixed point. On any h-stable P-orbit of **blocks** it likewise has exactly one fixed block; the action on its eleven translates is affine with this nonidentity multiplier. If h preserves all six point orbits, any fixed block consists either of all six fixed points, or of five points in one P-orbit plus a fixed point. The latter violates the difference bound. But the thirteen P-orbits of blocks require at least three h-fixed orbits, since 13≡3 mod5. This excludes that action.

## One regular orbit of size 55 and one orbit of size eleven

Write the regular points as (r,x) with r modulo 5 and x modulo 11. Write the remaining points as S(x). Choose coordinates in which P translates all x and h sends (r,x) to (r+1,3x) and S(x) to S(3x). Its sole fixed point is S(0). Any h-fixed six-block consists of S(0) and the five regular points (r,3ʳt). A five-cycle inside the small P-orbit is excluded as above. Thus each short orbit is specified by t modulo 11. Two distinct short block orbits have distinct t.

Let b be the number of short block orbits of size eleven and q the number of long ones of size 55. The count is b+5q=13. In the j-th long representative let a_j be its number of S-points. A point of the small orbit occurs in one block from each short orbit, and in 5a_j blocks from the long orbit. Since it lies on thirteen blocks, the sum of the a_j equals q. The 55 pairs inside the small orbit give the sum of binomial(a_j,2) equal to one. Exactly one a_j must be two, exactly one must be zero, and the others would be one. Therefore q=2 and b=3. We need a short frame of three t-values, one long block with two S-points and four regular points, and one long block of six regular points.

In the specified action every unordered pair of points has trivial stabilizer, so the 2,145 pairs form 39 orbits of size 55. A short block orbit covers three pair orbits and a long block orbit covers fifteen. All affine transformations t↦ut+c on the eleven frame parameters preserve the search: multiply all coordinates x by u and then add 3ʳc on regular layer r. These coordinate changes normalize the acting group. The triples of parameters have just two affine classes, represented by {0,1,2} and {0,1,3}, of sizes 55 and 110. After removing the nine covered pair orbits, each class leaves just thirty columns.

## Exhaustive final check

Normalize the two small points in the first long block to S(0) and S(1). The group acts regularly on the 55 unordered pairs in that orbit, so each eligible long block orbit has a unique representative with that prescribed pair. Enumerate all four additional regular points, discarding any forbidden or repeated pair column. For the other long block, include the regular point (0,0) as an anchor and enumerate five more regular points. Each orbit occurs six times at this anchor. All admissible long blocks really do have a full orbit: a nontrivial stabilizer would contain an element of order five or eleven. Neither type of block can be fixed by such an element under this point action.

| Short frame | First long block orbits | Second long block orbits | Complementary pairs |
|---|---:|---:|---:|
| {0,1,2} | 7 | 17 | 0 |
| {0,1,3} | 2 | 11 | 0 |

A complement would cover the thirty residual pair orbits exactly once and hence, after development, give an actual 2-(66,6,1) design. Run `python3 verify.py` for the independent set-based checker that canonicalizes complete block orbits. Run `node verify.mjs` to regenerate the group, all pair columns, both short frames, the eligible blocks and their mask comparison.

## Normalizers of order-eleven subgroups

The normalizer of P in any 2-(66,6,1) design has no prime divisors other than 2 and 11. An element of prime order outside 2, 5, 11 centralizes P because Aut(P) has order ten. A prime greater than five then cannot move its six point orbits and would act within each one by a translation, which only has order one or eleven. The prime three requires a separate case. If a commuting order-three element fixes a P-orbit setwise it fixes it pointwise; a nontrivial such element would therefore fix 33 points. An order-three automorphism of a 2-(66,6,1) design fixes at most fifteen: through a moved point at most one of the thirteen blocks is invariant, that block has at most three fixed points, and every other block has at most one. The commuting three-action would have to permute the six P-orbits freely and combine with P to give two regular C33 orbits. W102 ruled out precisely this direction design in [GROUPS.md](https://github.com/tharunekam/math-work/blob/d902b42dd18a2fd493498891af6423b884126a7e/research/lefttosolve/mo-460505/GROUPS.md). The order-55 theorem handles the prime five in the normalizer. The eleven-subgroup itself has order eleven by the semiregularity above.

These exclusions do not eliminate an order-eleven action by itself or produce a full 133-point geometry.
