# Gluing prescribed external planes

A six-direction block supports a rooted Steiner triple system on 13 points. Besides the root, put points 2d and 2d+1 on each local direction d=0,...,5. Six root lines are fixed. Completing the local plane amounts to covering the 60 cross-direction pairs exactly once by twenty triples. There are 160 eligible triples. These local choices are independent across direction blocks because distinct blocks meet in at most one direction and hence share at most one already fixed root line.

## Two and three prescribed lines

Any two distinct eligible triples occur in a common local plane exactly when they have at most one point in common. Three distinct eligible triples occur together exactly when every pair passes this test and the supports of the three triples do not all belong to the same unordered partition of the six directions into two threes. Each support must then equal one side of that partition. A triple of directions and its complementary triple carry a total of exactly two local lines by the incidence identity in ../gluing/ProjectionCut.lean.

Two independent computations check the converse. The first takes the 26 rooted versions of the two published STS(13)s, generates their 115,200 distinct labelled systems using fibre permutations and sign flips, and compares orbit signatures. The second constructs the systems from the pair incidence matrix without seeds or symmetries, and records every two-, three- and four-line subset of every system.

| Test | Satisfying the preceding local test | Actually extendible |
| --- | ---: | ---: |
| Two lines with no repeated point pair | 11,040 | 11,040 |
| Three pairwise extendible lines | 433,760 | 431,040 |
| Four lines for which every three extend | 10,552,320 | 10,201,680 |

The 2,720 exceptions for three lines form three orbits of sizes 160, 1,920 and 640. With four lines there are 350,640 further obstructions. One is the four triples (0,2,9), (0,3,8), (0,4,7), (0,5,6). At point 0 they pair off both points of each of directions 1,2,3,4. The fifth nonroot line through 0 would have to use the two points of direction 5, whose pair is already on a root line. Each three of these four extend.

## Passing from local triples to external planes

A prospective external plane assigns one sign to each direction of a 13-subset X. Its secants must induce a Steiner triple system on X. Every secant prescribes one signed line in the six-direction block that carries it. Repeated prescriptions of the same line are identified. The proposed sections can be realized simultaneously if and only if the prescribed rows in every block extend to a local rooted plane. Necessity is restriction, and sufficiency follows by choosing a completion independently on each block, taking their union and adjoining the 66 root lines. Each of the 78 pairs of points in each section is covered by its prescribed line.

For pairwise disjoint projection sets, one sign section per set can always be glued simultaneously. A six-direction block is secant to at most two of the projections. If two occur, the two prescribed rows are disjoint. More generally specify zero, one or two opposite sign sections per projection. Whenever a six-block is secant to two projections, their requested numbers must sum to at most two. This condition suffices because it leaves at most two distinct compatible rows in every six-block. The complementary multiplicity identity proves necessity. This concerns chosen distinct sections with opposite signs on a doubled projection.

The standard-library Python program glue.py accepts a direction packing and JSON arrays of signed directions. It exhaustively searches the remaining 60-column incidence matrix separately on each root block, writes concrete lines on request, and verifies pair uniqueness and closure of each listed plane from the assembled lines. On the existing 118-block table it independently builds 2,426 lines, including both sections, with 1,500 pairs still missing. The individual local completions are free choices. The file rebuilt118.json records the resulting incidence counts.

## Five disjoint projections, conditional on a complete direction design

Suppose a full 2-(66,6,1) direction design contains five pairwise disjoint projections of size 13. Write ∞ for the remaining direction. Each projection has 26 secants. A block is secant to zero, one or two projections. Write b,a,t for the respective counts. Then a+2t=130 and b+a+t=143, so b=13+t. Every block of the first kind contains ∞, as otherwise its six points would meet some one of the five projections more than once. There are only thirteen blocks through ∞. Thus t=0 and b=13. All thirteen blocks through ∞ meet every group exactly once, and all 130 secant blocks have one triple, three singletons and one omitted group. All ten opposite-sign lifts can therefore be constructed simultaneously from such a design.

Let M_ij count secants focusing on group i and omitting group j. Every row sum is 26. Let C_j denote column j's sum. Counting the 169 pairs between i and j gives C_i+C_j+2(M_ij+M_ji)=78. Indeed, 13 pairs are used at infinity. The i-focused blocks contribute 3(26−M_ij), and the j-focused blocks contribute 3(26−M_ji). The remaining three classes of secant blocks contribute 78−C_i−C_j+M_ij+M_ji. Sum the relation over the four j distinct from i, and use the total of all column sums, 130. This gives 5C_i+182=312. Consequently every column sum is 26 and M_ij+M_ji=13 for every pair of groups.

There is a pointwise parity condition. For a point p in group a, fix another group b. Among the twelve incident secants let m omit b, f focus on b and s meet b once. Then m+f+s=12. Counting the thirteen pairs between p and group b gives 1+3f+s=13, so m=2f. In particular, the 26 blocks omitting any fixed group have even incidence degree at every point. The accompanying FiveProjections.lean checks the arithmetic and the block-partition identity. The hypotheses are incidence counts, and existence of the full direction design is still open.

## Reproduction

Run these commands in this directory. Both C++ programs require C++20. The independent enumerator direct.cpp reads no files.

```sh
python3 -B seed.py
c++ -std=c++20 -O3 -Wall -Wextra -Werror patterns.cpp -o patterns
./patterns rooted-models.txt
c++ -std=c++20 -O3 -Wall -Wextra -Werror direct.cpp -o direct
./direct
python3 -B glue.py ../unrestricted/directions118.txt two-sections.json
lean -DwarningAsError=true FiveProjections.lean
```
