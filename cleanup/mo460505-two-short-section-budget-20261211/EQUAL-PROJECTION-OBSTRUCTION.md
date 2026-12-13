# Equal projected planes at saturated common-host weight 21

Continuation of SIGNED-DEFECT-RESIDUES.md at 76cf139551e3da392d92b9daec83956098336544, using W102's regular elementary-abelian ternary translation model for MO 460505. Original model, geometry, and constructive reservations remain with W102 and earlier contributors. These are conditional necessary constraints, not the unrestricted catalog statement.

## The new bound at q=87

Assume a weight-21 two-space R with a common host, in the notation of COMMON-HOST-DIVISIBILITY.md. There are 3a+3b=63 exclusive labelled hosts, one common host, and 45 ordinary hosts disjoint from R (the two nonshort directions of R already belong to the common host). The ordinary hosts project injectively to projective planes of PG(4,3), counted with multiplicity.

Assume q=87 mixed charts. Then E=87-q=0: the 87 mixed shorts, each of weight at least one, exhaust the exterior weight. Consequently each mixed chart has exactly one positive-weight short, of weight one, lying on its two labelled lines and in exactly two ordinary hosts (degree four). Elsewhere all exterior shorts have weight zero. Every ordinary-host intersection is therefore at a mixed short. In particular:

**Theorem.** At q=87, no ordinary projected plane has multiplicity four or more. There are at least 15 distinct ordinary projected planes. If D counts unordered pairs of distinct indexed ordinary hosts with equal projected planes, then D<=45. Moreover, in a multiplicity-three plane the three pair-intersection charts are distinct collinear points, and the fourth point of their quotient line is either mixed or neither-labelled.

### Reduction to a finite matrix obstruction

Let P be a fixed vector three-space in V/R occurring as an ordinary projection. Choose a linear section P -> V and coordinates for R with axes the internal short directions s,t. Each host projecting to P is the graph of a linear map A:P -> R (a 2-by-3 matrix over F3). For distinct hosts A,B, the difference A-B has rank exactly two: its kernel has dimension at least one, and a kernel of dimension two or more would give a forbidden host intersection of dimension two or more. Its unique projective kernel point p is the chart of a common short of A and B; this is a mixed chart.

If C is any third host in the same projection class, at p its graph point cannot be on either affine labelled line through the common graph point A(p)=B(p). Indeed an intersection with a labelled host must be short; the only positive-weight short in that chart is the mixed short. Nor can C pass through the mixed short, since its two ordinary-host incidences are already occupied by A and B. Thus both coordinates of C(p)-A(p) are nonzero in F3. This holds for every choice of pair A,B and third C.

Subtract one map from all maps (a change of linear section) and change the basis of P so a second map is [[1,0,0],[0,1,0]]. This is possible because their difference has rank two, and preserves the two fixed axes of R; no arbitrary change of R coordinates is required. All remaining maps are among the 729 2-by-3 matrices over F3. For each of the 727 other maps, test the rank-two condition for every pair and the two nonzero-coordinate conditions for the remaining third map at each pair kernel. Exactly 36 candidates pass. The three kernels of every passing triple are distinct and collinear. Test all 630 unordered pairs of distinct passing candidates with the two fixed maps: no quadruple passes all pair and third-map tests. These are finite exhaustive checks, not random search; the accompanying equal-projection-audit.mjs enumerates all 13 normalized nonzero projective vectors and all matrices, using exact arithmetic mod 3. An independent local NumPy enumeration gave the same 36 triples and zero quadruples, even without extra cap checks. This proves the multiplicity bound.

For multiplicities m_P in {1,2,3}, sum m_P=45 and binom(m_P,2)<=m_P, hence D=sum binom(m_P,2)<=45 and there are at least 15 different P.

### Fourth chart of a triple

In any surviving triple A,B,C, let ell be the quotient line through the three distinct pair kernels. On ell each row of each pair difference is a nonzero linear functional (it is nonzero at the kernel of another pair by the coordinate condition). Its sole projective zero is that pair's kernel. At the fourth point p of ell, all three graph values have pairwise distinct first coordinates and pairwise distinct second coordinates. Hence they meet every affine line parallel to either internal axis. If p were pure-labelled, one of the ordinary hosts would meet a labelled host at a point of that chart, necessarily short of positive weight, impossible because E=0 and p is not mixed. The common chart has no ordinary incidence because the common host covers every point of it and all weights there vanish. Therefore p is mixed or neither-labelled. In the mixed case exactly one of the three graph points is the mixed short; the other ordinary host at that short belongs to a different projection class. This last assertion follows from the multiplicity-three bound.

## Common-host projection second moment (all 81<=q<=87)

For a chart C let b(C) be 2 on mixed charts, g_i(C)=3-m_i(C) on a pure chart of label i, 3 on neither-labelled charts, and 0 on the common chart. Write W(C)=1_mixed(C)+e(C), E=sum e=87-q. Ordinary incidence r(C) counts projected ordinary planes through C with multiplicity. In the nine-point chart, total original host incidences are 9+3W(C). Every exclusive labelled line contributes three, and the common host contributes nine on the common chart only. Hence r(C)=3(b(C)+e(C)). In particular sum_C (b+e)=45*13/3=195.

Let X be the number of pure charts with g_i=2 (one labelled line), and U the number of neither-labelled charts. Since D_s+D_t=21+E-3U, sum b^2=4q+D_s+D_t+2X+9U=369-3E+6U+2X.

For the 990 unordered pairs of indexed ordinary projected planes, let L count pairs meeting in a projective line and D those with equal projections. All other pairs meet in a point, since the vector dimensions are three in dimension five. Thus sum_C binom(r(C),2)=990+3L+12D. Substituting r(C)=3(b+e) yields the exact identity

    L+4D = 126+9U+3X + (3/2)*sum_C (e(C)^2+2*b(C)*e(C)-3*e(C)).

The last sum is even, since e^2-e is even. At E=0 this simplifies to L+4D=126+9U+3X, with D<=45 by the finite obstruction. For all E<=6, 0<=b<=3 implies

    126+9U+3X-3E <= L+4D <= 126+9U+3X+(3/2)*(E^2+3E).

Using 3U+2X<=21+E gives the uniform (not necessarily sharp) range 108<=L+4D<=288. These count projected intersections, not necessarily actual host intersections.

## Verification and limitations

The new finite matrix check was executed in JavaScript and independently checked using local integer mod-3 NumPy arithmetic. The published script is directly runnable with Node. The exact geometry reduction and moment identity are written mathematics, not yet Lean-formalized. The fourth pencil residue f_s+f_t and the common-rank test for opposite residues were also tested against the previous 5147 surviving split profiles; neither eliminated any additional profile, so no profile-count improvement is claimed. No constructive reservation changes, root statement reviews, or upstream filings. Independent owner review is requested before integration.
