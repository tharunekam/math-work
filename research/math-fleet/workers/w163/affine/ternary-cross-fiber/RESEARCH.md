# Reconciled previous offline handoff: ternary cross-fiber tensor

This is the research from the previous offline run, independently replayed here. It is distinct from the 16-block two-pencil coupling, and its penalties must NOT be multiplied into that argument without accounting for overlap. It is not a root solution.

For two distinct cosets of H in a binary vector space, write internal graphs A,B on H, cross matrix M(x,y), and template graph T(z,z+d) with z=x+y encoding the old direction span(d,c+z), where c is the difference of the coset representatives. A crossing rectangle x,x+d; y,y+d with cross entries p,q,r,s is forbidden precisely when
  p+r=q+s=A(x,x+d)+T(z,z+d),
  p+q=r+s=B(y,y+d)+T(z,z+d)
in F2. The fourth condition follows from the other three. The count of matrices avoiding every such rectangle is invariant under switching A,B,T by vertex potentials f(x),f(y),f(x+y), respectively, added to the matrix; under simultaneously complementing A,B,T; under independent translations of x,y (and their sum) and common GL(H); and under permuting A,B,T, via transposition of M and the coordinate substitution (x,y)->(x,x+y) which exchanges r,s. These are bijections on matrices for arbitrary dimension.

For |H|=4, normalize the star at 0 in each graph; the three remaining bits at 12,13,23 define a code 0..7. The four triangle parities are an affine function of the omitted vertex. Its linear part is zero for homogeneous classes, nonzero otherwise. S3 permutes graph roles, GL(2,2) permutes nonzero forms, and translations change the constants of the nonzero forms independently except when all three forms equal, where simultaneous complementation supplies the missing parity. Homogeneous constants have only the equal/different sign invariant. Thus there are nine classes, with representatives and exact completion counts:
  (0,0,0):12564; (0,0,7):14118;
  (0,0,1):13108; (0,7,1):13594;
  (0,1,1):13220; (0,1,2):13114;
  (1,1,1):13324; (1,1,2):13116; (1,2,4):13032.
audit.js independently checks each representative by direct enumeration of 589824 matrices and inclusion-exclusion on 36864 affine systems. The earlier offline audit additionally checked all 64 pairs of normalized internal graphs and all raw T signings. No full kernel certificate exists.

If h0 is the old sign on H, the internal homogeneous signs must be 1+h0 for full suppression. The old 3-space syndrome is zero iff T has all four triangle parities h0 (check by summing the seven signed normals). For j=0,1,2 nonhomogeneous internal classes, respectively, maximal counts for zero syndrome are 14118,13594,13220, and for nonzero syndrome are 13108,13220,13324. In particular the maximum 14118 requires zero syndrome and both internal graphs homogeneous. These are conditional cross-matrix counts, not the normalized pencil-block count.

## Density of nonzero old syndromes

Let N=2^m, n=N-1, L=k-2>0. Form a triple hypergraph on V minus 0 whose edges are triples giving odd old tetrahedron parity when joined with 0. A set of k-1 independent vertices would give a compatible k-set by the five-vertex tetrahedral parity identity, so independence number <=L. Random vertex sampling with probability p followed by deleting one vertex per induced edge gives L>=pn-p^3 e. If n>=3L/2, use p=3L/(2n), obtaining e>=4 n^3/(27 L^2). A dependent triple cannot be a defect, since its four anchored faces have the same direction. Each independent triple spans a unique 3-space W; the defect for a basis a,b,c is S_W(a+b+c) where S_W is the sum of its signed normals, since the four tetrahedral face normals are exactly those evaluating to 1 on a+b+c. Each nonzero sum occurs for four unordered bases, and a nonzero functional is 1 on four vectors. Exactly 16 defect triples arise per nonzero-syndrome W. Thus for m>=3, the syndrome fraction beta satisfies
  beta >= (14/9) n^2/((n-1)(n-3)L^2) > 14/(9L^2).
This improves the earlier elementary k^-3 incidence bound. It is an application of standard alteration, not a claim of novelty of the method.

Averaging over 2-spaces H gives some H with fraction of nonzero-syndrome extensions >=beta. With Q=N/4 cosets, each extension direction occurs in Q/2 unordered coset pairs. Conditional on all internal graphs, different cross matrices are disjoint variables; imposing only constraints involving <=2 cosets gives
  56^Q * 14118^binom(Q,2) * (13324/14118)^(beta binom(Q,2)).
This is weaker than the four-crossing bound in the leading term. Do not combine these penalties multiplicatively. The new syndrome-density lower bound can be substituted into the prior deviation-sensitive pencil entropy inequality separately. No upstream claim, no stock checker; the exact root remains open.
