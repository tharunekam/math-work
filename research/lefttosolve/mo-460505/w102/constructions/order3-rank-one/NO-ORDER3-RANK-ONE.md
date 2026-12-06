# Complete exclusion of Jordan type (3,2,2) in the regular ternary model

Conditional on the regular translation model on F_3^7 with (v,k,m)=(2187,3,27). This excludes an entire residual linear symmetry type, not the unrestricted MO 460505 theorem. It extends BALANCED-FIBERS.md (ac1cf3e555e54283a92bc34f95f20df2b0c85eaa) and NO-UNIFORM-SHAPE.md (29b09051d9a363370b2d957b1d55b3269e266648). No Bose intervals or W124's independent direction design are changed.

Use the exact orbit-label conditions and balanced four-label cells C_v from BALANCED-FIBERS. The quadrangle representatives are Q=(1,3,9,13), (1,3,10,12), (1,3,10,14), using the symmetry reduction of NO-UNIFORM-SHAPE. Let a=9=(1,0,0). For three translation-normalized four-sets A,B,C and a cell-line direction d in {1,3,4,5}, define

    G_d(A,B,C) = {u in H : (u+A+B+C) avoids {0,-a+d,-a-d}}.

Here d is lifted into the last two H coordinates. For actual cell sets A_v+f(v), the sum of the three offsets on each line must belong to the corresponding G. This condition is exact for the cross-cell cap restrictions.

## All-planar case

A normalized four-set is planar if its affine span has dimension two; then its unique annihilator f0 is a projective nonzero linear functional on H. The complete local enumeration finds 18,6,12 planar shapes out of 35,12,16 classes respectively. Their annihilators are respectively {14,16,17}, {13}, {13,16} (the same ternary encoding is used for dual coordinates). Each group contains six shapes, and every annihilator takes value 1 on a.

For every quadrangle and every d, no admissible triple of shapes contains planar shapes with two different annihilators: the corresponding G is empty. Since any pair of cells lies on a line, all planar shapes in an actual cap must have the same annihilator. When all three shapes have this annihilator, their sumset is the full kernel and G is its unique allowed coset. This was checked on all 672,224,448 direction-tagged unordered triples (with repetitions). Equivalently, the four-set triple sum is all of the two-dimensional kernel, and the forbidden projections are {0,-1+f0(d),-1-f0(d)}. Thus f0 applied to each allowed offset line sum has the value 1 when f0(d)=0, and -1 otherwise.

There is no affine-plane offset function with these prescribed line sums, even if all nine planar shapes are allowed to differ. In detail, for each of the four line families indexed by the linear forms i,j,j-i,j+i on F_3^2, let K_l = sum_v l(v)^2 f(v) (H-valued). The identity (j-i)^2+(j+i)^2 = -i^2-j^2 in characteristic three forces the sum of all four K_l to vanish. But if every line in a direction has constant projected sum c_d, then f0(K_l)=2 c_d=-c_d. Exactly one of the four directions has f0(d)=0 (the restriction of these annihilators to the last two coordinates is nonzero). Hence sum_d c_d=1+3*(-1)=1, contradiction. Thus the nine cells cannot all be planar.

## Exhaustive heterogeneous case

If there is a nonplanar shape, translate the nine cell indices to place one at (0,0). This is valid for the abstract cap constraints because the line direction and the forbidden sums are unchanged by translation of the cell plane. Enumerate all shape assignments with nonplanar origin, pruning only when a line has no possible completion. At a complete assignment all twelve G are nonempty. Both independent enumerations retain exactly 23,664, 2, and 2,786 assignments respectively, with no affine offset function for any.

For the direct offset reconstruction, adding an affine-linear H-valued function preserves all line sums, so set f(0,0)=f(0,1)=f(1,0)=0. Write R_i and C_j for the three row and three column sums, with equal total T. All normalized matrices of offsets with these sums are

    [0, 0, R0]
    [0, x, R1-x]
    [C0, C1-x, R2-C0-C1+x].

The main diagonal (j=i) has sum R2-C0-C1-x. Enumerate each allowed main-diagonal sum D and set x=R2-C0-C1-D. Check all six diagonals individually against their own G. This exhausts all offset functions for each shape assignment; each of the twelve G was computed from the actual three shapes on its line, not from a uniform-shape relaxation.

A separate moment-based check does not reconstruct offsets: for a parallel class with three line sums s0,s1,s2 define T=s0+s1+s2, M=s1-s2 and K=s1+s2. The four T must coincide, the diagonal first moments must satisfy M_(j-i)=M_j-M_i and M_(j+i)=M_j+M_i, and the four K must sum to zero. For each of the four directions enumerate all triples of permitted line sums, store allowed K for each (T,M), and test the simultaneous relations. These are necessary identities for any offset function, so zero survivors is sufficient for exclusion without assuming a converse.

## Replays

| Q orbit size | local classes | planar classes | complete assignments with nonplanar origin | direct offset matrices tested | survivors |
|---:|---:|---:|---:|---:|---:|
|72|35|18|23664|14283183|0|
|54|12|6|2|4|0|
|108|16|12|2786|1894576|0|

The independently executed JavaScript verifier uses lexicographic translation classes, fixed-order cell assignment with pair and triple support, and direct offset reconstruction. It is at 6f5ab598cb54173faca7eae58583b82d4c8ebdf9, Git blob d1e7150493115f2b47ce1d29da617827e2e5998a, read back byte-for-byte. Run node verify-all-shapes.mjs. It checks all listed counts.

The separate compiled C++ replay uses bit-mask classes, generalized arc consistency, minimum-domain branching, and the necessary moment identities. Its counts (nodes, dead nodes, leaves, feasible) are (29108,496,23664,0), (3,0,2,0), (3416,6,2786,0). Executed g++ 14.2.0, -O3 -std=c++17; source SHA256 b714625e6c5755bbe02c9341a1f56077782f7c74c0e3f1af4220c63b51c44b6e; stdout SHA256 4e0d2b7c53ec09bf76f87cf5808652307a6d0830e7983b71016b372e1d4e9a58. The first development run found an inverted sign in the planar-projection assertion; that assertion was repaired and both completed enumerations agree. No result uses the failed run.

The intermediate two-shape verifier (16952f4208ea9be38eb31cf0ecd30d358f2c0c77) is subsumed by this proof.

**Conclusion:** a regular ternary translation witness cannot admit a linear automorphism of Jordan type (3,2,2). Combining with the earlier order-nine and elementary-nine exclusions narrows the possible residual nonidentity linear symmetry to order three with Jordan type (3,3,1). Asymmetric translation models and nontranslation models remain open. No Lean-kernel verdict or upstream root submission is claimed.
