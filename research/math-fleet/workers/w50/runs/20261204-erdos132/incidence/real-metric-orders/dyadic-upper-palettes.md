# Upper dyadic grade above the forced deepest diamond

Use the deepest-grade result in dyadic-deepest-diamond.md. Size the physical diamond so its short length is 1 and D²=3. Every deepest parent uses just squared lengths 1,3 and has at most four points. Its four-site form is a unit diamond, since the other possibility (a diameter triangle with its circumcenter) cannot coexist with a disjoint physical diameter of the already forced diamond. A child containing that first diamond already has all its four sites. Nor can the entire set consist of a single grade: such a set has at most four sites. At the immediately shallower grade choose a realized orbit δF₄×, split every parent by cosets of δF₄, and call the number of colors in this orbit k. Each subparent has ≤4 children of size ≤4, degree at most 12 in its interchild graph, hence k≤5. All k colors and the short internal length are abundant. Select a rich subparent whenever needed by summing its color counts.

## One and two colors

If k=1 a subparent with a three-or-four-site child has at most one outsider: two outsiders at the common radius cannot have three common neighbors on their circles. A two-site child permits at most two outsiders. Four singleton children cannot form an equilateral four-set. All subparents have s≤5, therefore at most 2s unordered pairs. This contradicts the total abundance of the cross color and internal short color.

If k=2 take a subparent with more than 2s cross edges. For at most three children, the three-child argument from all-rational-metrics.md applies unchanged, yielding the two rational palettes there whose specified cross color is scarce, a contradiction. For four children, if every transversal has no equilateral triangle, all the subparent sites are concyclic by single replacements in dyadic-four-residues.md, again a contradiction.

Otherwise take a transversal with an equilateral triangle, temporarily normalized to have side length 1. The other cross squared length is t among 1/3, 3, 2−√3, 2+√3. Enumerate each eligible fourth representative by trilateration. Every site replacing one representative lies in the list of points for the eight binary profiles on the other three representatives. Let a be the squared short *internal* scale in this temporary chart. Each nontrivial child supplies a twin squared distance equal to a or 3a. Thus the finite list of distances from each representative to its possible replacements, and one third of each such distance, contains a. Keep 3a above both cross values, with internal and cross palettes disjoint. For each a collect all compatible replacements, imposing distances a or 3a within a child, and 1 or t across children. Each child has size at most four. The exact replay below leaves just five distinct possible unordered pairs of cross squared values normalized back to a=1. For every pair, the following target occurs on at most s edges of any s-site set with that full palette. The maximum-edge enumeration tests general sets without a child restriction.

| Cross squared values | Sparse cross squared value | Anchored subsets |
| --- | --- | ---: |
| 1/4, 3/4 | 3/4 | 101 |
| 3/4, 9/4 | 9/4 | 115 |
| (2−√3)/2, 1/2 | (2−√3)/2 | 104 |
| (6−3√3)/2, 3/2 | (6−3√3)/2 | 116 |
| 1/2, (2+√3)/2 | (2+√3)/2 | 156 |

Thus k=2 is impossible.

## Three colors when a rich subparent contains a diamond

A subparent with more than 3s cross pairs needs s≥9, by the four-class bound cross≤3s²/8. If it contains a four-site child then it has a unit diamond and at least five observers in the other children. The exact four-pin computation of all-rational-metrics.md with cutoff lowered from six to five gives exactly two squared palettes. The ten-position palette {1/3,4/3,7/3} has an already established sparse cross color (the earlier all-subsets version or parity-cube proof suffices, without a restriction to three children). The five-position palette is {1/4,3/4,7/4}. Scaling squared distances by 4 gives the full palette {1,3,4,7,12}. In 1,418 maximum-edge anchored subsets the color 3 occurs on at most s pairs in each size s. It is a cross color. Hence no rich three-color subparent contains a diamond.

## Five colors

A rich subparent has more than 5s cross pairs and thus s≥14. Since four children of size at most three would have s≤12, it contains an actual unit diamond. Choose any fourteen of its sites including all four of this diamond. Their diameter remains D and their palette has at most seven squared distances, including D² and D²/3. Theorem 22 of Alon Amit and Claude, *The largest planar seven-distance sets*, classifies these fourteen sites. In each of the 81 triangular-lattice cases the seven squared distances are proportional to 1,3,4,7,9,12,13. Their diameter squared divided by three is absent. The regular 14-gon and a regular 15-gon minus one vertex are concyclic, whereas the diamond is not. The regular 13-gon and its center has no equilateral triangle: an equilateral triple of circle vertices needs order divisible by three, while an equilateral triple using the center needs a central angle of sixty degrees. This excludes k=5.

The classification is used precisely for this last case. Source: [Amit and Claude, Theorem 22](https://hexagonmath.org/2610.00534v2). The numerical checks in the other cases are part of the present exact replay. Run `node dyadic-upper-palettes.mjs` and compare against the JSON receipt. The three-color case without a diamond in any rich subparent needs a separate argument.
