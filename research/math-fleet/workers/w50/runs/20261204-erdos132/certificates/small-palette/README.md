# Eleven through sixteen points

The multiplicity of a distance is its number of unordered pairs. A realized length is rare when its multiplicity is at most the number of sites. The data file `certificates/small-palette/small-physical-spectra.jsonl` contains the complete list of edges, sorted physical length labels, and multiplicities for 124 explicitly realized configurations. Every word runs through the pairs (i,j), i<j, in lexicographic order. Labels are zero-based and ranked by increasing length. Triangular coordinates (x,y) denote (x+y/2,√3 y/2); the squared distance is dx²+dx dy+dy². For regular models the entries give the unit circumradius, polygon order, retained vertices j representing exp(2πij/order), and presence of the origin as the final site.

## Classification inputs

Xianglin Wei, *Classification of Eleven-Point Five-Distance Sets in the Plane*, Ars Combinatoria 102 (2011), 505–515, Theorem 1.1 and Figure 1 on p.506, proves that the four eleven-point five-distance classes are X₁, X₂, X₃ and X₄ = R₁₁. [Open-access original](https://combinatorialpress.com/article/ars/Volume%20102/volume-102-paper-45.pdf#page=2)

Alon Amit and Claude, *The Largest Planar Seven-Distance Sets*, [arXiv:2610.00534v3](https://arxiv.org/abs/2610.00534), give the following computer-assisted classification theorems. The coverage of the physical configurations in this note relies on those published results. The exact coordinate and frequency computations are independent of the authors' exclusion certificate machinery.

* Theorem 28 gives four and sixty-four eleven-site classes with five and six lengths, one and fourteen twelve-site classes with five and six lengths, and three thirteen-site classes with six lengths. All sets with at least eleven sites and at most six lengths occur in those cells. This packet includes only the five-length cell at eleven sites.
* Theorem 22 gives 84 fourteen-site sets with at most seven lengths: 81 triangular pieces with squared lengths proportional to 1,3,4,7,9,12,13, plus R₁₄, R₁₅ minus a vertex, and R₁₃ plus its center.
* Theorem 16 gives sixteen fifteen-site sets with at most seven lengths: R₁₅ and fifteen triangular pieces with the same seven lengths.
* Theorem 1 gives exactly two sixteen-site sets with at most seven lengths, the triangular pieces E₁ and E₂, and excludes any larger set with at most seven lengths.

For triangular completeness, inequivalent representatives are compared using every ordered diameter anchor, both orientations, and sorted longitudinal projections and signed area coordinates, rationally normalized by the squared diameter. The minimum of these lists is a complete invariant of similarity on the coordinate sets. The 10, 81, 15, and 2 distinct six/seven-length lattice shapes found at 12, 14, 15, and 16 sites realize the complete lattice-class counts in the respective theorems.

## Frequencies

| Sites | Lengths | Classes | Rare-count histogram |
|---|---|---:|---|
| 11 | 5 | 4 | 2 once, 3 twice, 5 once |
| 12 | 5 | 1 | 3 once |
| 12 | 6 | 14 | 3 once, 4 nine times, 5 once, 6 three times |
| 13 | 6 | 3 | 3 once, 5 once, 6 once |
| 14 | 7 | 84 | 3 in 49 classes, 4 in 30, 5 in 2, 7 in 3 |
| 15 | 7 | 16 | 3 in 12 classes, 4 in 3, 7 once |
| 16 | 7 | 2 | 3 twice |

In Wei's order the eleven-site rows are [21,13,10,9,2], [20,12,10,10,3], [18,12,10,12,3] and [11,11,11,11,11]. The first three delete (1,0), (2,0) and (1,1) from the twelve-site five-distance parent in the packet. The fourth is R₁₁.

The unique six-distance twelve-site class with exactly three rare labels has [22,15,13,10,4,2] at squared lengths 1,3,4,7,9,12. The five-distance twelve-site class has [24,15,12,12,3], so two twelve-site classes attain the global minimum. The thirteen-site triangular H has [24,18,15,12,6,3], while R₁₂ plus its center has [12,24,12,12,12,6], and R₁₃ has six equal multiplicities 13. A fourteen-site sharp example has [26,19,16,17,5,2,6].

## Consequences for unrestricted configurations

If there are k realized labels and at most r rare ones, for r≤k the total number of unordered pairs is at least (k−r)(n+1)+r. At n=11, at least six labels and at most one rare would need 61 pairs, exceeding 55. Wei's four configurations give the sharp global minimum 2. At n=12, at least seven labels and at most two rare would need 67 pairs, exceeding 66. At n=14, at least eight labels and at most two rare would need 92 pairs, exceeding 91. The catalogue rows give the global minimum **3** at both n=12 and n=14.

At n=15, at least eight labels and at most one rare would cost 113 pairs, exceeding 105. The table proves there are at least two rare labels on every fifteen-site set. The separate thirteen-site argument in `../../finite/thirteen-exact-minimum.md` already establishes the sharp global mathematical minimum 3 using the published nine- and ten-site classifications. It checks the 10,049 indexed seven-length ten-core extensions, then reduces the exceptional [4,4,14,14,14,14,14] frequency pattern to 470 rigid nine-site algebraic orbits. Two independent complete extension computations leave 1,129 distinguished four-matching completions and no critical histogram. The companion `../../finite/thirteen-nine-to-ten-cores.md` supplies 35,591 explicit three-vertex covers on those records. The unclosed step is a full Lean physical completeness transfer for the external classification and its extension lists. The table here directly rechecks the three six-distance classes.

At n=16, at most one rare label with eight available lengths requires exactly the pattern [1,17,17,17,17,17,17,17] on the 120 unordered pairs; nine or more labels already exceed the pair budget. The diameter of a finite planar set is rare by the planar diameter-edge bound. It is therefore the unique edge ab of the singleton label. Deleting either a or b leaves a fifteen-site set with at most seven lengths and with every multiplicity at most 17. The table and the complete fifteen-site classification leave only regular R₁₅, since all fifteen triangular rows have a multiplicity of at least 27. Two regular 15-gons sharing fourteen sites have the same circumcircle (use three common sites) and their common vertex determines every other vertex on that circle. This would make the two deletions equal, contrary to their different deleted endpoints. The two seven-length sixteen-site rows each have three rare lengths. Hence every sixteen-site set has at least two rare lengths.

The coordinate certificates and arithmetic consequences here do not supply a Lean proof of the external classification theorems.