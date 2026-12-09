# Exact nonvector-plane orbit equations for affine companions of the residual order-three symmetry

Scope: the regular ternary translation model of MO 460505 at (v,k,m)=(2187,3,27). This is an independent restriction on the surviving linear Jordan type (3,3,1), not a solution of the registered existence theorem. No reserved constructive intervals are touched.

Inputs: CAP-SECTIONS.md, PROJECTIVE-TRIANGLE.md, PARALLEL-GRIDS.md, STABILIZED-PROJECTION.md, and order3-rank-two/CHART-NORMAL-FORM.md. The latter proves that the fixed host H contains exactly four short directions Q, that the only shorts in E=ker N^2 are in Q, and that each short direction in F=im N^2 can support either zero or three other g-fixed vector hosts. Here g=I+N has Jordan type (3,3,1), M=im N, H=ker N, dim(E,M,H,F)=(5,4,3,2), H intersect M=F. Put q=|Q intersect PG(F)|, so q=0,1,2. Let j=3r be the number of g-fixed vector hosts other than H, with 0<=r<=q.

## 1. Three affine companions and their invariant lines

Choose b in H minus F. For i=0,1,2 let g_i(x)=g(x)+i*b. All three are geometric automorphisms, since all translations are automorphisms. They have order three, and g_1,g_2 have no fixed points because b is not in M. They preserve E. For x outside E, the three distinct orbit points have sum N^2 x != 0, hence are not ordinary affine collinear. Inside E, the orbit of x is either a fixed point or the ordinary affine line x+F3*(Nx+i*b).

No g_i-invariant geometric line is long. Indeed invariance of such a line forces its long translation family to be invariant under g. Its unique vector host must be g-invariant. On H the restriction is identity, so the only fixed coset is a coset in E and any three-point orbit is an ordinary affine line. On any other invariant host the linear restriction is a nontrivial element of the cyclic order-three local stabilizer; it permutes the three long families cyclically, so none is invariant. (For g_0, individual long lines in H are of course fixed pointwise; the exclusion concerns lines on which the action is a nontrivial three-cycle.) Thus every orbit outside E is a noncollinear geometric triangle and belongs to its unique invariant plane.

There are exactly 648 exterior point orbits for each g_i. There are nine H-cosets in E. For g_0, eight moved cosets have step vector Nx in F minus zero, one coset for each nonzero vector. Exactly 2q of them carry short orbit lines, nine lines in each such coset (18 per short direction in F). For g_1 and g_2 the nine step vectors run through i*b+F, one per coset; this affine chart has precisely 4-q short directions, nine lines in each such coset. No other nontrivially invariant lines occur.

## 2. Invariant vector planes

Every invariant vector plane is a coset of a g-invariant vector host. The nine H-cosets in E are invariant for all three actions, and no other H-coset is invariant.

For a different invariant host K, the restriction has a length-three Jordan block. Thus K intersect E=NK, a two-dimensional space contained in M, and K has one dimension outside E. In particular (K+M) intersect E=M, so b is not in K+M. The condition that a coset x+K is fixed by g_i is Nx+i*b in K. It is impossible for i=1,2. For i=0, there are 3^(3+2-3)=9 invariant cosets, because K intersect M=NK has dimension two. All nine cosets meet H: there are |H|/|H intersect K|=9 such cosets, and each is invariant since H is fixed pointwise. Each of these contains 3 points of H, 9 points of E, and 18 points outside E. Hence they account for six exterior point orbits per coset, or 54 per invariant host K.

## 3. Invariant nonvector planes intersect E in zero or nine points

A nonvector plane P invariant under g_i meets each H-coset in at most three points. An orbit contained in E whose step direction is nonshort generates its whole H-coset: its three ordinary affine collinear points are not a geometric line, and the H-coset is a closed 27-point plane containing them. Such an orbit cannot lie in P. Thus P's intersection with E consists of fixed points (only for i=0) and nontrivially invariant short lines. Each moved H-coset contributes at most one of these lines.

For i=1,2, P has no fixed points. Its 117 geometric lines are permuted with cycles of lengths one or three; the number of fixed lines is divisible by three. There are at most 4-q available cosets of short orbit lines, so P contains either zero or three such lines, and |P intersect E|=0 or9. If its translation stabilizer is a short direction s, P contains no short line of another direction. There is only one available coset for each short direction, so P cannot contain three invariant lines; it is disjoint from E.

For i=0, the fixed-point count |P intersect H| is 0 or3 by the intersection bound and the congruence mod three on 27 points. If it is zero, at most 2q<=4 invariant short lines can lie in P, again with a count divisible by three. A free plane has at most one short line of each direction, hence at most q<=2 invariant lines. A plane stabilized by a short direction contains no short lines of other directions, hence at most two invariant lines. Both cases force zero. If P meets H, that intersection is a fixed geometric line. The number of additional invariant lines is 2 modulo three and at most 2q<=4, so it equals two. In this case |P intersect E|=9. For a free P those two lines must have distinct directions in F, requiring q=2. For a stabilized P they must both have its stabilizer direction s in Q intersect PG(F); its line of fixed points is then also an s-line, since translation by s preserves both H and P. In particular every g_0-invariant nonvector plane with stabilizer s outside F is disjoint from E.

## 4. Orbit multiplicities and three simultaneous equations

Write S for the translation stabilizer vector subspace of a nonvector plane: it is zero or a one-dimensional short direction. If some translate is fixed by an affine companion, then its translation orbit is g-invariant and gS=S. In the one-dimensional case this means S lies in H, since an order-three linear operator on a one-dimensional ternary space is identity.

For a g-invariant translation orbit, choose P and write gP=P+c. Applying g three times gives N^2 c in S. The translates P+x fixed by g_i correspond to solutions of
    c + Nx + i*b in S,
counted modulo S.

If S is zero or contained in F, the equation has either zero or 27 solutions modulo S for each i. Indeed ker N has size 27, and for S contained in F the image M contains S, giving 27*|S| solutions before dividing by |S|. As b is outside M, at most one of the three i is soluble. In any one such class the fixed translates differ by vectors in E, since Nx in S implies N^2 x=0. Their E-intersection cardinality is therefore constant.

If S is a short direction of H outside F, N^2 c in S forces N^2 c=0 since im N^2=F. Hence c in E=M+S. All three equations are soluble, each with exactly 9 solutions modulo S, since M intersect S=0. As shown in section 3, all these fixed planes are disjoint from E.

Let U count g-invariant nonvector translation orbits with stabilizer a short of H outside F. This same U contributes 9U fixed nonvector planes disjoint from E for each companion. Let A_i and B_i count the remaining nonvector translation orbits which contribute 27 fixed planes for g_i, with E-intersection size respectively 0 and9. These counts exclude U. A single such orbit can be assigned to at most one of the six counters. The exterior orbits of points belong to unique invariant planes. A fixed nonvector plane disjoint from E contains nine such point orbits, and one with nine E-points contains six. Therefore
    648 = 54*j*[i=0] + 9*(27*A_i+9*U) + 6*27*B_i.
Dividing by 81 yields the three exact necessary equations
    8 = 2*r + 3*A_0 + U + 2*B_0,
    8 =       3*A_1 + U + 2*B_1,
    8 =       3*A_2 + U + 2*B_2.

These apply to the actual full geometry, independently of any projective cap normalization or Bose embedding.

## 5. Additional bounds and consequences

If q=0 then r=B_0=0. If q=2 then B_1=B_2=0 (only two available short orbit cosets). In either case the three equations imply U in {2,5,8}. Thus either extreme quadrangle type necessarily has at least two g-invariant stabilized nonvector translation orbits, all with a short stabilizer outside F. When q=2, r+B_0 is either zero or three; the latter requires U=2. In particular if there is a fixed vector host other than H, U=2 and B_0=3-r.

If q=1 let s be the unique short in F. Each g_0-fixed nonvector plane meeting H must be stabilized by s, because a free plane cannot contain two invariant moved lines of the same direction. Its three E-lines are the one in H and the two moved lines in the two opposite s-step H-cosets. In each of these two moved cosets there are nine invariant lines, hence 81 pairs between them. A pair can lie in at most one geometric plane (distinct planes share at most one line). Every B_0 orbit yields 27 distinct fixed planes, each using one such pair. Each of the j=3r invariant vector hosts other than H yields nine fixed planes using one such pair: the two moved orbit lines of its nine-point intersection with E lie in precisely the two s-step cosets, since the restriction has Jordan type (3) and its fixed line is short s. Thus 27 B_0+9j<=81, or B_0<=3-r. For either fixed-free companion, exactly three moved cosets have short lines. Each B_i orbit yields 27 fixed planes using one line in each coset, hence using 27 distinct pairs between any chosen two of those cosets. The 81 available pairs give B_i<=3 for i=1,2.

The exact finite integer relaxation now has six rows for q=0, 24 for q=1, and six for q=2, counting the tuple (r,U,B_0,B_1,B_2,A_0,A_1,A_2). In the q=1 case U lies in {0,1,2,3,4,5,6,8}. The survivors are necessary arithmetic patterns, not constructions.

## 6. Capacity inside the quotient by each outside-F stabilizer

For a fixed short s outside F let U_s count the U orbits with this particular stabilizer. Every such orbit has a g_0-invariant representative P, disjoint from E, and P/s is a nine-point Sidon set K in the six-dimensional quotient V/s (STABILIZED-PROJECTION.md). The quotient operator has Jordan type (3,3). K is the union of three g-orbits of length three, all outside E/s, each projecting to a constant nonzero vector of V/E. The 36 unordered pair directions of K are distinct. None is fixed by g: otherwise uniqueness of the pair would force g to preserve that pair, and a permutation of order dividing three on two points fixes each point, contradicting K's disjointness from E/s.

There are 40 projective directions of E/s, of which four belong to the quotient fixed space H/s. The remaining 36 are the available directions for K-pairs in E/s. Each of its three point orbits supplies three pairs in E/s, and a pair of distinct point orbits supplies nine further such pairs exactly when their two V/E vector labels coincide. Thus for e(P) the number of equal-label orbit pairs, the exact count is 9*(1+e(P)). The labels cannot all be equal: that would put P in one coset of E, whose affine span has dimension five, contrary to NONVECTOR-SPAN.md. So e(P) is zero or one.

The difference direction sets of distinct translation orbits with this same s are disjoint by STABILIZED-PROJECTION.md. Moreover, for any vector host containing s, its quotient directions are forbidden to these difference sets: a pair of distinct vertical s-lines in a common host coset would give at least six common points of two distinct geometric planes. Let a_s count the vector hosts other than H containing s whose intersection with E has dimension two. Each excludes one further quotient direction in E/s outside H/s, and the excluded directions are distinct (two hosts sharing one such projected direction would share a two-dimensional space containing s). Consequently
    9 * sum_{P-orbit with stabilizer s}(1+e(P)) + a_s <= 36.
In particular U_s<=4. If q=2 and U=8, the two shorts outside F each have U_s=4, all their point-orbit labels are distinct, and a_s=0 for each. This couples the new orbit equation to the existing rank-one host packing conditions.

## 7. Projected block restrictions

For each of these K, its induced simple 2-(9,3,3) design of projected geometric line orbits is g-invariant. No projected block can be fixed by g: by STABILIZED-PROJECTION.md a projected block determines a unique vertical line orbit and hence a unique long translation family. Such a family cannot be fixed by g, because its invariant host would have nontrivial cyclic restriction (H cannot contain a realized line: H contains s). Therefore none of the three complete point-orbit triples is a block. Each point orbit has three unordered pairs, each of which occurs in three blocks; each such block has exactly two points from that orbit. The three point orbits together force 27 blocks of the type (2,1,0) and leave exactly nine transversal blocks of the type (1,1,1).

A g-fixed vector host realized in P contributes three projected blocks: the block set must be g-invariant and nonempty, the fixed-block exclusion gives a multiple of three, and the host's projected blocks are disjoint and number at most three. Their three-element orbit must consist of transversals, since a block containing two points from one point orbit necessarily overlaps one of its g-images. Thus at most three g-fixed vector hosts can be realized in any single such P.

## Verification

The independently executed standard-library coordinate verifier is verify-affine-orbits.py, commit 13476b7603219decc47e98a5f4585e92fa0ae5ed, Git blob 9317f38f16efab74ca9c82f368f23910a91e352b, SHA-256 d8ae78c947b3165cc2007d7a0872d86661ee749f1d1bc0f3e89ddd123bfcc167. It constructs all 108 invariant cyclic three-spaces directly from physical vectors, checks 26,487 coset-action decisions including H, every point orbit for each of the three actions, every compatible shift for each possible stabilizer in H, and the finite integer relaxation. The published source was read back and matched the executed local blob. Actual run exited zero.

The incidence deductions in sections 3--7 are mathematical proofs using the pinned structural inputs, not assertions that a geometry was generated by the coordinate verifier. No Lean-kernel acceptance, unrestricted result, or upstream submission is claimed.
