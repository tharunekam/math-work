# Two affine instances outside the mobile-blocker coloring criteria

The registered predicates are `OMA.R_Erdos19_erdos_19_R1_H2_R1_H1_R1.H3` (uniform) and `OMA.R_Erdos19_erdos_19_R1_H2_R1_H1_R1.H2` (strictly nonuniform). Their common source is [the upstream reduction at 0b319a3](https://github.com/lefttosolve2/open-math-agents/blob/0b319a3eeccd7cad1847713dd73934b8cfca56a4/reductions/Erdos19.erdos_19.R1.H2.R1.H1.R1.lean#L6920). These are universally quantified augmentation statements, with the structural assumptions on the displayed packing written explicitly.

## Uniform H3

Take all the affine lines in the three-dimensional vector space over the field of four elements. There are n=64 points, (64−1)/(4−1)=21 directions, and 16 four-point lines in each direction. Hence the family has m=336 lines. Each point belongs to 21 lines, and each line meets 4·20=80 *other* lines. Distinct lines meet in at most one point.

For the closed density test, the pencil and common-hitter bounds are d=21 and M=21+3²=30. At rank r=4 the inequality would be

    (336−1−64)·16 < (128−4·20)(65−30), or 4336 < 1680.

Keeping the actual 80 blockers replaces 4336 by (336−1−80)·16=4080. The other coloring criterion would require 336+2(21+9)+16=412≤192. All three tests fail.

To witness the H3 premises, split the 16 lines of each direction into eight pairs, use one line per pair as leader, put its partner in the remainder and take U empty. Then k=168, and 64<k. In a fixed affine plane select its four rows and four columns. For each of these two directions, pair the four selected lines with four distinct parallel lines outside the plane. The remaining eight lines in that direction can still be paired. Choose all eight selected lines as leaders. Give weight +1 to the rows, −1 to the columns, and 0 to other leaders. The total weight vanishes, and at every point the incidence-weight sum vanishes. Every packing group consists of two disjoint lines. Conditions quantified over U hold vacuously.

The other numerical premises hold: 2r²−r=28≤64, 64≤80, three parallel lines are disjoint, and 2n+2=130≤336. Any matching has at most 16 lines, so 2n+|M′|≤144≤337. In the U+ premise its first antecedent implies 2T≤2n. Thus its conclusion 2n+T+1≤336 holds even at T=n.

## Strictly nonuniform H2

Adjoin a new point to one line in a third direction, leaving all other lines as before. Now n=65 and m=336. One line has five points, the others have four. The new point lies on no other line, so every line still meets exactly 80 others. The packing, the eight nonzero trade weights and the vanishing incidence sums persist. The numerical premises include 28≤65, 65≤4⌊61/3⌋=80, 65+2·4²−2·4+1=90≤336 and 16·65<10·336. The N-CS implication has false antecedent 336≤130. A matching has at most 16 lines, so 65+2·4·3+|M′|≤105<339.

For the hereditary rank interval [4,5], the rank-specific H values are H(4)=76 and H(5)=89. Thus the variable-rank criterion requires 336+89≤195 and does not apply.

Both examples admit the explicit 21-coloring by direction. The full direction classes give saving 336−21=315, strictly above the saving 168 of the displayed pair packing, so they also witness the required augmentation. The packing supplied above is an instance of the hypotheses of the registered H2/H3 predicates. It is not a global maximum-saving packing or an inclusion-minimal noncolorable family. If an EFL configuration is wanted, use the lines as shared vertices and add private vertices to each point-clique until its size is n. This preserves the family of shared supports.

These incidence counts and witnesses are mathematical checks. They have not been encoded as a Lean construction of the finite affine space.
