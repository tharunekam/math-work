# Reconstructing a full sequence of signed balls from four projected degree vectors

The input at each radius consists of counts for each first primitive column, second primitive column, translation trace (t,c) and rotation trace (t,y), where t=a+d, y=b−c. At even levels the counts are split by the actual generator-sign character. Each table has O(n²) entries while G has order of magnitude n³. No occupied-matrix coordinates are provided to the reconstruction command.

Each pair of labels yields a bipartite incidence multigraph. A matrix is one marked edge. In addition to the determinant column graph, the two primitive-column-to-rotation-trace graphs admit simple affine descriptions:
    
    a·t−c·y=a²+c²+1,          d·t+b·y=d²+b²+1.

Either primitive column with an incident trace pair reconstructs the matrix directly. For instance d=t−a, b=y+c. At odd modulus the affine line condition for the first primitive column is equivalently (2a−t)²+(2c+y)²=t²+y²−4. In particular, at an odd prime the number of matrices at a fixed trace pair equals p−χ(−1) for t²+y²≠4, and p+(p−1)χ(−1) at t²+y²=4. To count u²+v²=s for s≠0, the elementary identity Σ_u χ(u²−s)=−1 follows by counting (u−v)(u+v)=s; for s=0 use Σ_{u≠0}χ(u²)=p−1. Conjugation by S acts as central reflection (u,v)↦(−u,−v) in these coordinates.

For every projection pair, subtract all previously fixed occupied edges from both degree vectors. A unit-capacity maximum flow between the two families gives an artificial realization of those residual degrees. The saturated unit edges determine orientations. Every edge crossing strongly connected components is fixed, by the alternating-cycle argument in forced-incidence-sphere-bounds.md. Propagate along the valid inverse, D and off-pure central symmetries. Recompute residuals and iterate across all six pairs. Edges whose remaining fiber is empty or completely full can be fixed before sending a flow.

At n=14 every one of the 2,016 matrices is determined at each of the 16 nontrivial balls. Only seven genuine maximum-flow computations are needed in total; the remaining deductions follow from fiber capacities and symmetries. The successive exterior sizes read from the reconstructed sets are

    4, 11, 20, 32, 52, 84, 135, 214, 311, 374, 338, 244, 130, 44, 18, 4.

In particular, the pivotal 374→338 comparison is recovered without a coordinate witness or adjacent-sphere input. The data packet contains exactly n and the four projected frequency vectors for each cut, with its uncompressed SHA-256. The verifier checks that checksum and returns how many matrix states were determined and the exact forced exterior of each separate ball.

Run `node reconstruct-trace-marginals.mjs trace-marginals-at-14.json`. This command never performs a Cayley BFS; the disjoint `--emit 14` mode reproduces the projected input from the original right-mark geometry. The byte-level expected reconstruction is recorded in trace-reconstruction-at-14.json.
