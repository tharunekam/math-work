# Two maximum covers at every vertex do not improve the mD+1 bound at radius two

With k=m+2 and m≥3, use a grid of b² vertices, where b=m+1. Group the first two rows into a single component, and make each remaining row a separate component. Two different vertices are red-adjacent precisely when they belong to the same component and their column labels differ. Every row is a red b-clique and every column a blue b-clique. The column label is a red coloring with b colors, and the row label is a blue coloring with b colors. Hence the graph avoids both monochromatic cliques of size b+1, and every vertex belongs to both types of b-clique.

All 2b vertices of the first component differ in exactly zero or two exterior coordinates. Points in the same column are twins; points in different columns differ at their two partners. A point in the first component and one in any singleton-row component differ at 3(b−1) exterior coordinates. Thus the punctured ball at radius 2 of each of the first 2b vertices has 2b−1=2m+1 neighbors. This exactly attains the positive-radius upper bound mD+1 obtained from the two global covers.

The construction concerns ordinary avoiding graphs with both covers at every vertex. Their order b² is smaller than true critical order, as is already certified by the independently checked mixed-module lower bound R(b+1,b+1)≥b²+b. Therefore a prospective stronger uniform estimate for true critical graphs would need some property beyond those two covers.

The program `node cover-sharp-census.mjs` checks all row/column colorings and anchors in the first sixteen constructions, and the exact distance to every vertex from each of the 368 asserted centers. The formal candidate operates at all m≥3.

# Neighborhood diversity in the literature

B. Bukh and B. Sudakov, *Induced subgraphs of Ramsey graphs with many distinct degrees*, Journal of Combinatorial Theory Series B 97 (2007), 612–619, Lemma 2.2 and its following remark, show that a C-Ramsey graph contains a linear-size diverse induced subgraph. At a fixed positive relative radius each center in that subgraph has at most n^δ exceptions, for any fixed δ>0 with constants depending on the parameters. The classical first-moment order bound makes every sufficiently large diagonal critical graph C-Ramsey for an absolute C. Consequently macroscopic separated profiles on a suitably chosen core are already known. The present finite ball results use every center, quantify small and mesoscopic integer radii, and exploit actual critical covers. The file RamseyRowBallDiversity.lean supplies a finite transfer from the usual open-neighborhood difference on a given diverse subgraph to the exterior-distance convention. The Bukh–Sudakov lemma itself is cited as a mathematical result and is not assumed as a Lean axiom.

Paper and published formulation: https://doi.org/10.1016/j.jctb.2006.09.006 and https://www.borisbukh.org/distinct-degrees.pdf.
