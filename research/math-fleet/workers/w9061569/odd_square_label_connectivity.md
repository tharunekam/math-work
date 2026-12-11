# Connectivity and cut obstructions for the actual middle-label multigraph

W9061569 G23, continuation of odd_square_completion_defect.md and odd_square_signed_trace.md; W103's rounded-cut attribution is retained. No root solution or external novelty claim.

Let D=2a+1>=5 be odd. Assume the established actual saturated high-mean graph data: G is simple C4-free on D^2 vertices, mean >=D and exactly h=aD vertices of degree >=D+1. Its classes H,M,C have respective degrees D+1,D,D-1 and sizes h,m=2a+2,c=h-1. Write A for adjacency, L for zero-codegree leave, X=A[H,C], Y=A[H,M], S=A[M,C], R=L[M,C]. Write T={v:(A1_H)_v=a+1}, U=V\T. The exact extraction gives |T|=h, A1_M=2 1_U, L[H,*]=0, L[M,M]=0, R column sum 2 and row sum 2a-1, X column sum a or a+1, Y+XR^T=J, and A^2=J+diag(g-1)-L. (All these are inherited; the new results are below.)

Regard R as the vertex-edge incidence of a loopless multigraph Rg on M, with one edge for every C vertex. Regard Y as the edge-vertex incidence of a simple graph Yg on M, with one edge for each H vertex in U; the other H rows of Y are zero. Simplicity follows because two distinct H vertices cannot share two M neighbors. The degree of b in Yg is a or a+1, namely (A1_H)_b. For each h in H, the low vertices adjacent to h form a matching in Rg, covering exactly the labels not used by its Y row. This follows entrywise from Y+XR^T=J.

## 1. Every actual Rg is connected

Suppose Rg is disconnected. Its regular degree 2a-1 is odd, so every component has even order by handshaking. For any such component the high-row matching covers an even number of labels there. Thus each nonzero Y row omits either two labels in that component or none; no Y edge crosses R components. Since Yg has minimum degree a, every R component has at least a+1 labels. There must be exactly two components M_+,M_- of size b=a+1 each. In particular a is odd, and since a>=2, a>=3. Yg is exactly two complete graphs K_b: its degree is a everywhere. All middle vertices therefore belong to U.

Define f on the original vertex set to be +1 on M_+, -1 on M_-, and 0 elsewhere. Define z on H to be +1 if its Y pair is in M_+, -1 if in M_-, 0 if Y row zero; extend by zero. Define w on C to be +1 if its R edge is in M_+, -1 if in M_-, extended by zero. Then sum f=sum z=0, the latter because both cliques have equally many edges.

For every C vertex with two M neighbors, those labels lie in opposite components: a within-component pair would already have a common H neighbor (the corresponding edge of Yg), contradicting C4-freeness. The same argument for each M vertex, which has two M neighbors, shows its M-neighbor pair also crosses. Thus S^T f_M=0 and A[M,M] f_M=0. Consequently Af=2z.

Since f is centered and supported on M, the Gram identity gives A^2 f=(D-1)f-2w (R^T f_M=2w_C). Dividing by 2 gives Az=a f-w. Since z is centered and supported on H, whose leave rows vanish and original degree is D+1, A^2 z=D z. Applying A to Az therefore gives
    D z=a Af-Aw=2a z-Aw,
so Aw=-z. At each low vertex the difference between the numbers of C neighbors in the two components is zero, and hence the original degree within C is even.

But there exists a low vertex in U. Indeed put t_H=|T intersect H| and t_C=|T intersect C|. At a high vertex its H and C neighbor counts both equal a or a+1 (subtract its Y row sum 2 or 0 from total degree D+1). Counting X incidences gives a h+t_H=a(h-1)+t_C, hence t_C=t_H+a. Since M subset U and |T|=h, 2t_H+a=h and t_H=a^2. Thus |C intersect U|=h-1-(a^2+a)=a^2-1>0. At such a low vertex the H count is a, the M count is 2, and the total is 2a, leaving a-2 original C neighbors. This is odd because a is odd. Contradiction.

This is a direct graph obstruction, not a rounded-cut or determinant relaxation. It uses the actual original adjacency twice. It rules out all disconnected middle-label multigraphs in saturated high-mean odd-square witnesses, with no nonsquare restriction.

## 2. Exact cut restrictions, including no bridges for D>=7

For a cut B of M, put b=|B|, e=|delta_Rg(B)| counting multiplicity, y=|delta_Yg(B)|. A high matching covers b minus the number of omitted Y labels in B. The parity of its number of crossing R edges is this number modulo two. Thus exactly y high rows require odd crossing count if b is even, and h-y high rows if b is odd. Each crossing R edge belongs to at most a+1 high matchings (X column sum). Consequently
    (a+1)e >= y                  (b even),
    (a+1)e >= h-y                (b odd).
Also e congruent b modulo 2 by handshaking in Rg.

For odd b, y<=b(m-b)<=(a+1)^2, so (a+1)e>=a^2-a-1=(a+1)(a-2)+1. Hence e>=a-1, and the odd parity strengthens this to e>=a if a is odd. For even nontrivial b, connectivity and parity give e>=2. For b<=a+1 the simple Y degree bound gives y>=b(a+1-b). Combining the even-cut bounds, e>=max(2,ceil(b(a+1-b)/(a+1))). In particular Rg has no bridge for a>=3. For a+1>=11 any 2-edge cut has an even smaller side b with b=2 or b>=a-1: otherwise 4<=b<=a-2 implies b(a+1-b)>2(a+1) (check the endpoints of this concave quadratic).

## 3. Parallel label capacity versus defect rank

Let E=R^T R-2I-L[C,C], rank r over Q (equivalently R). A family of k parallel R edges gives a principal E block P of size k with diagonal zero and every offdiagonal entry 1 or 2. Hence entrywise
    P circ P - 3P + 2J = 2I.
For a real symmetric matrix P of rank t<=r, write P=U diag(lambda) U^T from the spectral theorem. Expanding entrywise squares gives a sum of at most t(t+1)/2 rank-one outer products (one for each unordered pair of columns of U, with real coefficients of either sign). Thus rank(P circ P)<=t(t+1)/2. Rank subadditivity applied to the displayed identity yields
    k <= r(r+1)/2+r+1 = (r+1)(r+2)/2.
In particular every cut with smaller side b satisfies
    e >= b(2a-1) - b(b-1)(r+1)(r+2)/2.
If e=2 and b=2, the two labels must have 2a-2=D-3 parallel edges, so (r+1)(r+2)>=2(D-3). A rank o(sqrt D) witness at D>=21 therefore cannot have a 2-edge cut except at the nearly balanced sizes in section 2. This is an additional conditional rank obstruction on actual witnesses.

## 4. Stronger balanced-cut signed norm ledger (and a shorter connectivity proof)

For any balanced partition of M into a+1 labels on each side, let f on the old vertices be +1 and -1 on the two middle sides, zero elsewhere. Write
    z=(Af)_H/2,  v=(Af)_{M union C}/2,  w=R^T f_M/2 on C,
all extended by zero. These vectors have entries in {-1,0,1} by the exact middle-neighbor counts and the two R labels per C vertex. Let e and y be the crossing edge counts in Rg and Yg. Put V=||v||^2, V_C=||v_C||^2, and t_M=|T intersect M|.

The identities are
    A(z+v)=a f-w,
    Aw=-z+v_C+Lv,
    ||z||^2+V=a(a+1),
    ||w||^2=c-e,
    V=y-t_M/2.
The first follows by applying A to Af=2(z+v) and using A^2 f=2a f-2w. For the second, apply A to the first and use A^2=J+diag(g-1)-L; the J term vanishes since sum(z+v)=D sum(f)/2=0; H leave rows vanish, and D-g equals -1,0,1 on H,M,C. The norm sum follows from ||Af||^2=f^T A^2 f=2a||f||^2. The w norm counts noncrossing R edges. For the last equality, write t_H=|T intersect H|, t_C=|T intersect C|. The two X incidence sums give t_C=t_H+a, and 2t_H+a+t_M=h. Thus the number of nonzero Y rows is h-t_H=a(a+1)+t_M/2, and ||z||^2 counts its noncrossing edges.

Taking the inner product of Aw with z and using symmetry, we get
    -||z||^2 = <w,Az> = -||w||^2-<w,Av>
              = -||w||^2 - V_C - v^T L v.
(The equality <Aw,z>=-||z||^2 uses support disjointness and L[H,*]=0.)
Hence the exact new ledger is
    a^2-1-e+V+V_C = -v^T L v.                     (B)
In particular, v has V nonzero signed coordinates, so if P,N count its positive and negative coordinates then -v^T L v<=2PN<=V^2/2. This gives
    2(a^2-1-e+V+V_C)<=V^2.
It is a simultaneous original-adjacency and leave restriction, not just the matching cut bound. For a balanced cut with y=0, V=0 and necessarily e=a^2-1. Therefore if Yg is disconnected (necessarily two K_{a+1}), the Rg cut between its two components has exactly a^2-1 crossing edges. This yields a much shorter independent completion of section 1: if Rg is disconnected, the forced two-clique Yg has y=e=0, contradicting a>=2 directly, without the parity propagation at individual C vertices.

For an even balanced cut, the capacity inequality y<=(a+1)e combines with V<=y and (B); for e>0 this imposes a stronger coupled constraint on the original and leave signed neighborhood configurations. For example an even balanced cut with e=2 must have V^2>=2(a^2-3+V), and hence V>=1+sqrt(2a^2-5) for a>=3. No claim that this eliminates all balanced two-edge cuts.

## 5. Exact classification of a disconnected original high-label graph

If Yg is disconnected, its minimum degree a and m=2a+2 force exactly two cliques of size a+1. All middle vertices are U. As in section 1, the middle-neighbor pair of each middle vertex and of each C vertex with two middle neighbors crosses the two cliques. In particular each middle vertex has exactly one middle neighbor on its own side and one on the opposite side. The induced original graph on either side of M is a hollow 1-regular graph; thus a+1 is even. Consequently Yg is connected whenever D is congruent to 1 modulo 4 (this conclusion uses hollowness, not merely the Gram identity). In the disconnected Yg case, the original middle graph consists of alternating same-side and cross-side edges, so its cycles have lengths divisible by four, and by C4-freeness each length is at least eight.

For the balanced split of the two cliques, section 4 gives v=0, e=a^2-1, Af=2z, Az=a f-w, Aw=-z. Both f and w are centered: sum f=0 and the two sides of Rg have equal total degrees, so the numbers of internal edges in the two sides coincide. Applying the original Gram identity to w gives
    A^2 w=(D-2)w-Lw=-Az=-a f+w,
    Lw=a f+(D-3)w.
In particular Rw=a f_M. Since w is +1 or -1 on internal R edges and zero on cross edges, each middle label is incident to exactly a internal R edges and a-1 crossing R edges. Thus Rg has a precise equitable quotient [[a,a-1],[a-1,a]] in this case (with multiplicities). Its two internal subgraphs are a-regular multigraphs and its crossing bipartite subgraph is (a-1)-regular. On C, L[C,C] w_C=(D-3) w_C; also A[C,C] w_C=0 and S w_C=0, X w_C=-z_H. Furthermore
    E w_C = R^T Rw_C-2w_C-L[C,C]w_C=0,
and the original adjacency A annihilates the nonzero integer vector f+2w. The high-induced adjacency A[H,H] annihilates z_H, since Az has no H coordinates. These are exact additional kernel and regularity restrictions on actual witnesses, including square D. They do not exclude the disconnected Yg case for D congruent to 3 modulo 4.

## 6. Local two-label signed leave identity

The propagation behind (B) works for every centered vector f supported on M, not just balanced two-valued cuts. Use unscaled z=(Af)_H, v=(Af)_{M union C}, w=R^T f_M on C, extended by zero. Then A(z+v)=2a f-w and Aw=-z+v_C+Lv; taking the same inner products gives
    ||w||^2-||z||^2+||v_C||^2+v^T L v=0.

For distinct middle labels b,c take f=e_b-e_c. Let mu_bc count the C vertices bearing both leave labels; let y_bc and s_bc be the common-neighbor counts in H and C respectively (each binary). Let P be the original neighbors of b outside H that are not neighbors of c, and N the corresponding private non-high neighbors of c. The vector v is +1 on P, -1 on N, 0 elsewhere. No leave edges lie within P or within N because each pair shares an original neighbor. Thus -v^T L v=2 e_L(P,N).

The R row norms and overlap give ||w||^2=4a-2-2mu_bc. If t_b is the high-neighbor count of middle vertex b, its low-neighbor count is t_b-1 (the middle count is either 2 or 0). Therefore ||z||^2=t_b+t_c-2y_bc and ||v_C||^2=t_b+t_c-2-2s_bc. Substitution proves the exact local relation
    e_L(P,N)=2a-2-mu_bc+y_bc-s_bc.                 (C)
Since L[M,M]=0, the three contributions y_bc, s_bc, and the middle common-neighbor count sum to 1. Consequently a pair with s_bc=1 has mu_bc<=2a-3; a pair with y_bc=0 has mu_bc<=2a-2. For a two-label two-edge R cut, mu_bc=2a-2, so s_bc=0 and e_L(P,N)=y_bc<=1. This is a concrete new constraint on the private non-high neighborhoods in the surviving small-cut case, not an exclusion of all such cuts.

## Scope

The connectivity proof is unconditional within the established saturated high-mean profile. It does not assume bounded rank, a simple Rg, an external polarity embedding, or nonsquare D. It excludes a genuine graph family rather than a prescribed Gram relaxation. The cut and parallel bounds are further necessary restrictions. Connected multigraphs (including large-rank witnesses), unsaturated profiles, lower average and regular cases remain open. No claim of full Ramsey nonexistence. The complete graph proof is mathematical, not yet fully formalized.
