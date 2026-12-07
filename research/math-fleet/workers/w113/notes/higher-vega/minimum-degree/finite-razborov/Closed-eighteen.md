# A sparse half at closed minimum degree 18n/53

Let $G$ be a triangle-free graph on $n>0$ vertices with $53\delta(G)\ge18n$. Some set of $\lfloor n/2\rfloor$ vertices spans at most $n^2/50$ unordered edges. If $G$ has chromatic number greater than three, the set spans at most $999n^2/50000$. The latter bound is $0.01998n^2$. The computation treats arbitrary finite class sizes.

For the three-colorable case, $18/53>1/3$ and Corollary 1.3(b) of Bedenknecht, Mota, Reiher and Schacht gives $n^2/50$ for a floor-half. The proof below concerns the remaining chromatic case. [Published result, p. 3](https://www.math.uni-hamburg.de/home/schacht/2019/Andrasfai.pdf)

## The marked physical graph

Pass to a maximal triangle-free supergraph on the same vertices. Minimum degree and failure of three-colorability persist. The induced-hexagon extraction in Proposition 3.7 and the Grötzsch marked-subgraph lemma in the original reduction supply eleven physical marks. The precise calls appear in **GrotzschPhysical.lean**. Denote the eleven Grötzsch neighbor rows by $R_i$, the mark weights by $w=(3,3,3,3,3,2,2,2,2,2,4)$, and the marked adjacency matrix by $A$. The exact input checks $AC=10I$ for its integer matrix $C$.

Every vertex has an observed mask of adjacent marks. The 103 legal masks are independent in the marked graph. Physical adjacency implies mask disjointness. Eleven masks have score ten, namely $R_i$. For the remaining masks $r$ put $D_r=10-w(r)>0$. Let $m_i$ and $b_r$ be the physical sizes of these tight and deficient classes. Set $d=18n/53$, $h_j=\deg(j)-d$ for the marked degree surpluses, and $\eta=10-29d/n=8/53$. Weighted incidence counting gives
\[
 \sum_j w_jh_j+\sum_r D_r b_r=\eta n,\qquad
 m=\tfrac1{10}C\bigl(d{\bf1}+h-(\sum_{r\ni j}b_r)_j\bigr).
\]
All the surpluses and deficient-class sizes are nonnegative.

Measure class capacities in units of $n/29$, so their sum is 29. The preceding identity expresses the physical capacity vector as a convex combination of one generator per surplus or deficient class, with coefficients $w_jh_j/(\eta n)$ and $D_r b_r/(\eta n)$. The unperturbed center is also included. A surplus generator for mark $j$ has tight coordinates
\[
 w_i+\eta(29C_{ij}-w_i w_j)/(10w_j).
\]
A deficient-class generator for $r$ has tight coordinates
\[
 w_i+\eta(-29\sum_{j\in r}C_{ij}-w_iD_r)/(10D_r)
\]
and an additional $29\eta/D_r$ in class $r$. The complete marked membership and arithmetic input is **verified-jin.json**.

## Three exhaustive shapes of score-nine occupancy

The five masks of score nine occur cyclically in the order $417,834,676,360,720$. No four can be occupied. For each of the five four-mask choices, **marked-families.json** specifies nonnegative integer weights on the marks and four exhibited physical representatives. Each physical row meets at most $18/53$ of the total weight, and at least one of the exhibited rows meets strictly less. Summing over the physical vertices contradicts the stipulated minimum degree. The verifier tests these facts on every legal row and authenticates the physical rotations and reflections of the pentagon.

| Allowed and required masks, up to symmetry | Support patterns | Supply vertices | Checked half coordinates | Unordered quadratic entries | Gram dimensions |
|---|---:|---:|---:|---:|---:|
| Only two consecutive masks allowed, with either optionally absent | 11 | 885 | 136,800 | 392,055 | 477 rows × 10 columns |
| Two opposite masks required, intervening mask optional | 10 | 604 | 40,900 | 182,710 | 25 rows × 8 columns |
| A spread triple required | 5 | 202 | 13,000 | 20,503 | No nonzero rows |

These 26 patterns and the six excluded four- or five-mask patterns exhaust all 32 subsets. A required actual representative sees only disjoint masks. The second and third cases impose the sum of these degree inequalities. Some generators have negative tight coordinates, so each coefficient simplex is intersected with the physical coordinate half-spaces. The resulting vertices are found by exact determinants. A negative generator has only one negative coordinate. On the support of a vertex, every independent active coordinate inequality needs a generator negative in that coordinate. If a supporting generator is never negative there, a zero total makes that inequality identically zero on the entire support. Thus the enumeration chooses one negative generator for each independent active coordinate and at most one further generator. This characterization permits several different generators to be negative in the same coordinate.

When imposing the additional representative-degree half-space, the code keeps the nonnegative old vertices and intersections with possible old edges. Endpoints whose combined positive coefficient support contains $t$ generators can form an edge only if they share at least $t-2$ active physical inequalities. The simplex face on that support has dimension $t-1$. Including extra crossings of dependent constraints preserves coverage.

## Feasible halves and integer sums of squares

Each lottery row starts from a fixed tight-template half pattern $(M,p,r)$ and takes an integer-sorted feasible half of mass $29/2$ on each supply vertex. The priorities are incident masses to the fixed pattern, with explicit deterministic tie breaks. A second feasible half uses the updated priorities. The registered row parameter $t\in\{0,1,4\}$ selects the mixture with weights $(4-t)/4,t/4$. The adjacent-mask case has twelve rows with total integer multiplicity 999,999. Each other case has five rows of unit multiplicity. All resulting half masses and every coordinate capacity are checked.

Choose the same row across all supply vertices and mix its selected halves by the physical convex coefficients. This produces a feasible half of the given class vector. The averaged ordered disjoint-mask quadratic, divided by $2\cdot29^2$, bounds the expected unordered edge cost as a fraction of $n^2$. Let $H$ be its symmetric coefficient matrix minus $999/50000$, with positive per-vertex denominators cleared on both sides. Showing $x^{\mathsf T}Hx\leq0$ for all nonnegative real $x$ proves that some lottery row meets the claimed cap.

The file **eighteen-gram.json** contains literal signed integer vectors $T_i$ and an integer scale $s$. Absent vectors are zero. For each of the 595,268 unordered entries, the verifier checks
\[
 s^2H_{ij}+\langle T_i,T_j\rangle\leq0.
\]
Consequently $s^2 x^{\mathsf T}Hx\leq-\|\sum_i x_i T_i\|^2\leq0$. The first matrix has 2,610 positive coefficients before the Gram correction, the second has 25, and the third has none. Replacing one genuine nonzero first-branch Gram row by zero causes a positive entry and is rejected. All final pair tests use integer arithmetic. No numerical optimization is needed to reproduce them.

Distribute the chosen mass proportionally across physical vertices in each class. By disjointness this selection has no more physical edge mass than its computed cost. For odd $n$, scale down to total mass $\lfloor n/2\rfloor$. If two physical occupancies are fractional, transfer mass between them while fixing their sum. The quadratic restricted to this line is affine or concave, since its second-order coefficient is zero or the negative of the pair's adjacency. One endpoint therefore has no greater cost and makes at least one occupancy integral. Repetition gives the claimed set in the original graph.

Run **node verify-jin-eighteen.mjs** in this directory. It reconstructs every supply, half and integer quadratic, verifies every literal Gram entry, and matches the registered receipt **verified-jin-eighteen.json**. The accompanying Lean source **GramEntrywise.lean** gives the generic real sign implication. The finite proof was executed by the integer checker. A native Lean verdict for the complete physical theorem remains pending.
