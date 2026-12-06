# A parameter-only extension for finite dyadic difference packings

Suppose each positive difference formed inside one of the completed rows has a unique ordered representation across those rows. Let there be P marks and F such differences. A fresh row with 2^j sites admits a rotation with the following simultaneous guarantees. For any prime q with v=q(q−1)≤2^j, it contributes precisely

    s = ceil((q−1)²/(q−1+2F))

marks, creates s(s−1)/2 new internal differences, and places at least ceil(st/v) marks among its first t sites for every 0≤t≤v. Only the cardinalities P,F enter the bound. At t≥v all s marks have been counted.

Use the cyclic CRT ruler of q−1 labels modulo v described in PhaseLift.md. Build a graph on its labels. For each old positive difference d, join labels separated by d modulo v when such a pair exists. If d is zero modulo v there is no pair of distinct labels. Otherwise there is at most one unordered edge for this d by directed difference uniqueness, including when both signs coincide. Thus the graph has at most F edges.

In a random order of the vertices, keep each vertex that precedes every neighbor. This gives an independent set, and a vertex of degree e survives with probability 1/(1+e). Cauchy–Schwarz gives an expected size of at least (q−1)²/(q−1+2F). Choose a successful order, thin the independent set to exactly s labels, and rotate its characteristic sequence to start immediately after a minimum of its centered partial sums. Every initial segment now contains at least its proportional share of the marks. Rotation preserves difference residues. Within the fresh row its positive distances are unique, and none equals an old distance. This proves the extension step and its stated update of F. All choices could be made by finite search.

Starting with the single mark 1 in row 0, the recurrence gives the registered R1.H1 counting and packing conditions with **d=2, K=2 for every horizon N≤6,410,649,269,476**. The certificate uses no stored mark lists or greedy search. RowExtension.py chooses the largest admissible prime at every row, starting with q=2 in row 1, and prints every parameter. For an inclusive cutoff x in row j, let r be the certified number of new marks so far. For r<s, the last possible x at this count is 2^j+floor(rv/s)−1. For r=s it is 2^(j+1)−1. The script checks the largest x of each such interval against ((P+r)(j+1))², recording the first failed lower estimate. Restriction to smaller horizons preserves the required differences and every earlier count.

These estimates construct finite witnesses using only the within-row uniqueness required by R1. The first failure is a limitation of this recurrence and prefix guarantee. The nonuniform epoch construction in RulerEpoch.md supplies a longer concrete witness. Both methods leave unbounded horizons at fixed d,K open.
