# Signed cycle-space obstruction for arbitrary vertex splits

Generation 19, Erdős 165. This is an auxiliary finite theorem, not an asymptotic equivalent, new Ramsey coefficient, or claim of priority. It extends the per-fiber odd-cycle selector from SplitHallCapacity.md to splits of arbitrary (possibly nonindependent) vertex sets and removes the full common kernel from the earlier affine counting argument.

## Quotient cycle spaces

Use the construction in SignedPartialSplitting.md. H has independence number a, X is the split set, Y the deleted set, and E is the set of surviving edges incident to X. Put m=|E|. A signing is a vector t in F_2^E. Candidate witnesses W are the (a+1)-subsets of V(H)-Y with W-X independent. Make a multigraph Q_W on W intersect X, together with a single root representing W-X if nonempty. Each edge of H[W] incident to X is an edge of Q_W (retain its original identity, even if parallel after contraction). There are no loops; edges between unsplit vertices are excluded. Let C_W be the binary cycle space of Q_W, padded with zeroes on unused coordinates of E. Equivalently, C_W consists of subsets of those edges with even degree at every split vertex: degree parity at the single root is then automatically even. Write r_W=dim C_W.

A candidate W lifts to an independent set in the signed split graph if and only if

    t dot c = 0 for every c in C_W.                       (1)

Indeed, the required label equations are l(u)+l(v)=t_uv with l(root)=0. Every such solution makes the sum of t around an even-degree edge set vanish, by summing its equations. Conversely choose a spanning forest of Q_W, start each component with label zero at one vertex (the root if present), and propagate labels along the forest. For any nonforest edge, its forest path plus the edge is a binary cycle, including a two-edge cycle for parallel edges. Its vanishing parity gives exactly the remaining edge equation. This proves (1), including isolated vertices, empty spaces and disconnected quotients.

The split graph has rank at least a+1 exactly when t belongs to the union of the annihilators C_W^perp. Thus a signing of rank at most a exists precisely when a linear functional on F_2^E is nonzero on every C_W; each such functional is represented by a signing in the standard coordinates.

## Compress the cover and quotient its common kernel

Identical C_W need only be counted once. If C_P contains C_Q, then C_P^perp is contained in C_Q^perp, so discard C_P; retaining the inclusion-minimal distinct cycle spaces preserves the cover exactly. In particular a zero cycle space makes the cover automatic. In what follows let F be this compressed family. Let C=sum_{W in F} C_W and d=dim C (d=0 for the empty family). Every signing in the common kernel C^perp gives identical admissibility to its zero coset; in fact every coset has the same admissibility pattern, determined by its restricted functional on C. The restrictions of coordinate dot products exhaust C^* by basis extension.

If the original split is oversized, |X|>|Y|+M(a)-|H|, every signing is unsafe. For d>0, counting the nonzero elements of C^*, which are covered by the annihilators inside C^*, gives

    sum_{W in F} (2^(d-r_W)-1) >= 2^d-1.                 (2)

This is stronger than counting in all m coordinates because the common kernel is removed, not just the all-zero signing. Indeed after division by 2^d it is equivalent to sum 2^(-r_W) >= 1+(|F|-1)/2^d. Here d<=m, and d is intrinsic to the compressed cover. Empty families do not cover, and a zero cycle space trivially covers; these cases are treated separately.

For strictness at the algebraic level take five distinct two-dimensional subspaces of F_2^3 and embed them into F_2^4 with last coordinate zero. Their annihilators in the three-dimensional dual consist of zero and five distinct nonzero points, so do not cover. The original m=4 count is 5(2^2-1)=15 >= 15, whereas (2) reads 5<7. This example concerns abstract spaces; it is not a claim that these five spaces arise from a rank-extremal graph.

## Exact selector via odd binary matroid circuits

A safe signing exists if and only if one can select c_W in C_W for each W in F so that no odd-sized subfamily has vector sum zero. Necessity follows by evaluating a safe functional: select c_W with value 1; every zero sum must have even cardinality. For sufficiency, define a functional on the span of the selected vectors by assigning a sum of vectors the parity of the number of terms. This is well-defined since any two representations differ by a zero-sum subfamily, which has even size. It is linear over F_2 and sends every selected vector to 1. Extend to F_2^E by completing a basis; represent it by a signing. Then (1) rejects every candidate. The empty family causes no obstruction, and selecting zero is immediately forbidden by its singleton relation.

If no safe signing exists, every selection has an odd zero-sum subfamily. Take an inclusion-minimal such subfamily. No proper nonempty subfamily can sum to zero: if it has odd size it contradicts minimality, and if it has even size its complement is a smaller odd zero sum. Hence this subfamily is a circuit in the binary vector matroid, of odd size at most d+1 (including singleton loops, if zeros are allowed). This extends the earlier odd-cycle criterion from independent X, where each local pair constraint is a graphic edge, to arbitrary quotient-cycle vectors. It is not a claim that odd circuits correspond to graph cycles in H itself.

## Linear representative capacity (sufficient certificate)

A useful sufficient condition for a safe signing is

    dim(sum_{W in J} C_W) >= |J| for every J subset F.      (3)

Here is a proof of the linear representative lemma, so no unproved matroid theorem is needed. Induct on the number of spaces. A singleton has a nonzero vector by (3). If some nonempty proper J is tight, choose independent representatives for J by induction. They span its entire sum T because dim T=|J|. Pass the other spaces to the quotient by T. For any subfamily K of remaining labels, the dimension of the sum of its images is dim(T+sum_{K} C_W)-dim T >= |K| by (3) for J union K. Induction selects independent representatives in the quotient; their arbitrary lifts in their respective spaces, together with the representatives of J, are independent. Otherwise every nonempty proper subfamily has dimension at least one larger than its size. Choose a nonzero representative from one space and quotient by its span; every nonempty subfamily of the remaining spaces loses at most one dimension and still satisfies (3). Induction again completes an independent selection. The empty family is immediate.

An independent selection has no nonempty zero sum and hence gives a safe signing by the exact selector theorem. Consequently every oversized split of a rank-extremal graph has a compressed subfamily J with

    dim(sum_{W in J} C_W) < |J|.                           (4)

In particular its full candidate cycle-space dimension must be examined, rather than merely the counts of individual cycles or witness sets. A stronger convenient sufficient certificate is a private coordinate for each selected cycle vector: its private edge appears in that vector and no other selected vector. The resulting matrix has identity rows on the private coordinates, hence the selection is independent. Condition (3) is sufficient, not necessary: the four distinct one-dimensional spaces generated by e1,e2,e3,e1+e2+e3 in F_2^3 admit the functional with all three coordinate values one, although their total dimension is three. Their unique nonempty relation has even size.

For a rank-extremal deletion-critical witness, (2), (4) and the odd-circuit statement apply to every X,Y with |X|>|Y|. The unresolved step is to find X,Y whose compressed cycle spaces admit an odd-circuit-free selection, or to deduce an asymptotic bound from the unavoidable odd circuits. This argument makes no occupancy or independence-distribution assumption. It gives no new Ramsey constant and no full solution.

## Verification scope

The finite audit enumerates small labelled triangle-free graphs, arbitrary nonempty split sets (including sets with internal edges), and selected punctures. It compares actual split-graph independence rank against the cycle-annihilator test, then checks the compressed union, common-kernel quotient, exact selector, and representative dimension condition independently. The companion Lean file formalizes the linear-functional selector reduction, the necessary parity constraint on zero sums, and explicit finite examples; the graph quotient, extension argument, and representative theorem above are mathematical proofs, not asserted to be kernel-checked by that file.
