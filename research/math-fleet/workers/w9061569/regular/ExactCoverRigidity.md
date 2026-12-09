# Exact-cover rigidity and linear leave-rank obstruction at every Ramsey lower-boundary order

Independent auxiliary continuation of `Erdos552.erdos_552.parts.ii`. W18/G16's adjacency-square and isolate-commutator identities, W103's rounded-cut and Ramsey reduction, and the weighted deficit moments and global excess-deficit bound from the preceding independent verifications are inputs. The new argument replaces the lossy matching/rank-based removal in the simultaneous-extension proof by exact-cover uniqueness. No claim of literature priority or solution of the canonical root.

## Theorem

Fix positive integers m,h. Let G be a finite simple C4-free graph of order N=D(D-1)+1-m, maximum degree D, and minimum degree at least D-h. Let L denote its zero-codegree leave (distinct vertices are adjacent when they have no common original neighbor). Uniformly as D tends to infinity, there is a constant c(m,h)>0 such that the number t of nonisolates in L satisfies

    t >= c(m,h) D^2.                                             (A)

Consequently over every field K and for every diagonal Q,

    rank_K(L+Q) = Omega_{m,h}(D).

This strengthens the earlier Omega(sqrt(D)) rank theorem at all fixed positive projective deficits, without a restriction on the degree histogram or on the field. The proof of (A) is entirely graph theoretic; it does not assume a small rank. At the exact Ramsey lower boundary n=(d+k)^2, N=n+d, the same conclusion t=Omega_k(N) and rank_K(L+Q)=Omega_k(d) holds for every fixed positive integer k and both parities, for any C4-free G of minimum degree at least d. It remains a necessary condition on hypothetical witnesses, not their universal exclusion.

## Exact-cover uniqueness lemma (new)

Let X be a nonempty binary row-column incidence matrix with s rows and b columns, with all column degrees between positive integers sigma and D. Suppose the columns are partitioned into m nonempty blocks C_i and every row contains exactly one 1 in each block. Suppose any two different columns have at most one common 1-row. A column set P is an exact cover if every row contains exactly one 1 in P.

If m>=2 and P meets two or more blocks, then

    s <= D (b - m sigma).                                       (1)

Proof: for a block C_i met by P, choose p in P outside that block. The at least sigma distinct rows incident with p meet distinct columns in C_i, by the pairwise codegree assumption. None of those columns can belong to P. Thus |P intersect C_i|+sigma <= |C_i|. For an unvisited block the same inequality holds: choose any column outside C_i, whose at least sigma rows meet distinct columns in C_i, giving |C_i|>=sigma. Sum over i to obtain |P|+m sigma<=b. Each row is counted exactly once by P, so s<=D |P|. This proves (1). If P lies in just one block, it is the entire block, since all columns have positive degree. For m=1 this last statement is automatic. Therefore the strict inequality s>D(b-m sigma) forces **every** exact cover to be one of the original blocks.

Sharpness of the strict inequality in the abstract incidence lemma: take m=2 and the edge-vertex incidence of a disjoint union of two K_{a,a}'s, with the two blocks the bipartition. Then D=sigma=a, b=4a, s=2a^2=D(b-m sigma), and mixed exact covers exist (choose one side from each component, of opposite global colors). This is an incidence example, not a C4-free host graph.

## Finite transfer to actual graphs (new)

Write A for the adjacency matrix, g=A1, f=D1-g, T={v:f_v>0}, H=V\T, F=sum f_v, b=|T|, e=F-b. Set S={z in H:ell_z=0}, where ell=L1. Assume D>m+1. The row formula and isolate commutator are

    ell_v=(D-1)f_v+(Af)_v-m,
    (AL)_zv=f_v(1-A_zv) for z in S.                            (2)

Thus all leave isolates are in S, (Af)_z=m on S, and any vertex v adjacent to some z in S has no leave neighbor in H (use (2) with every target in H and nonnegativity). The last property applies to good low vertices below; it need not hold for all low vertices.

Choose any subset T' of ordinary deficient vertices (f=1). Let P_bad=T\T', p=|P_bad|, b'=|T'|, S'=S\N_G(P_bad), s'=|S'|, and sigma=min_{v in T'} |N_G(v) intersect S'|. Suppose s'>0 and sigma>0. Every z in S' has exactly m neighbors in T', since it sees weight m and no bad deficient vertex. Pick z0 in S' and enumerate its m deficient neighbors as a_i. For each v in T', equation (2) and the absence of high leave neighbors give

    sum_{w in N_G(z) intersect T'} (L_wv + 1_{w=v}) = 1
    for every z in S'.                                         (3)

Hence C_i={v in T': v=a_i or L_va_i=1} partition T'; each z in S' meets exactly one vertex of every C_i by (3) applied to a_i. For each v in T', its closed leave neighborhood P_v within T' is another exact cover of the S' rows by (3). Distinct columns have at most one common row by C4-freeness. Column degrees are between sigma and D. If

    s' > D(b' - m sigma),                                      (4)

then the uniqueness lemma forces P_v to be its own block for every v. (For m=1 this conclusion needs no numerical condition beyond s',sigma>0.) Thus L[T'] is **exactly** a disjoint union of the m cliques C_i, not merely close to one.

Adjoin m mutually nonadjacent new vertices, with respective neighborhoods C_i. No C4 uses a new vertex: a cycle using just one would give a common old neighbor of a leave pair inside its clique; a cycle using two would require two common neighbors between disjoint cliques. The enlarged graph is C4-free on N+m=D(D-1)+1 vertices. For D>=15, Furedi's bound ex(q^2+q+1,C4)<=q(q+1)^2/2 for every integer q>=14, applied at q=D-1, gives

    DN-F+2b' <= D(N+m-1), hence 2b' <= F+D(m-1).               (5)

Reference: He, Ma and Yang, *Some Exact Results on 4-Cycles: Stability and Supersaturation*, CSIAM Trans. Appl. Math. 4 (2023), 74-128, DOI 10.4208/csiam-am.SO-2021-0006, abstract and Theorem 1.1. No prime-power condition in this upper bound. The extension construction itself is valid also for smaller D; (5) uses the stated extremal bound.

In particular, if s',sigma>0 and 2b'>F+D(m-1), then necessarily s'<=D(b'-m sigma). An explicit threshold version: for a real a in [0,D] let T' consist of f=1 vertices having at least D-a neighbors in S, and let p=b-b'. Since |S'|>=|S|-Dp and sigma>=D-a-p (each good vertex has at most one common neighbor with each bad vertex), if |S|>Dp, D-a>p, and 2(b-p)>F+D(m-1), necessarily

    |S| <= D (b - m D + m a + m p).                            (6)

This is an exact finite certificate independent of any matrix rank. Its hypotheses also ensure T' nonempty. The new ingredient is (1)-(4); previous extension arguments could only retain many vertices after a rank-dependent deletion.

## Deficit control when almost all vertices are isolates

We reproduce the needed prior weighted deficit estimates to make the proof self-contained, with the original attribution. Suppose, for contradiction, that a sequence with fixed m,h has D->infinity and t=N-|S|=o(D^2). Let F_j=sum f_v^j, x_v=(Af)_v on T, y_v=(Af)_v-m=ell_v on H, Y=sum_H y, X=sum_T x+Y. These are nonnegative and x,y are supported on at most t vertices. The exact first moment is

    X=DF-F_2-m(N-b).                                          (7)

Using A^2=J+diag(g-1)-L gives ||Af||^2=F^2+(D-1)F_2-F_3-f^T L f. For v in T the f-weight of its leave neighbors is at least ell_v minus its number of high leave neighbors. The sum of crossing leave degrees is at most Y, and f_v<=h. Hence

    f^T L f >= (D-1)F_2-mF+sum_T f_v x_v-hY.

Subtract m^2(N-b) and the nonnegative cross term 2mY from ||Af||^2, and use Cauchy-Schwarz on the at most t nonzero coordinates. This yields

    X^2 <= t [F^2+mF-F_3-sum_T f_v x_v+hY-m^2(N-b)].          (8)

Equations (7),(8) imply F=mD+o(D). Indeed, if F>=2mD along a subsequence, then for large D, (7), F_2<=hF, N<=D^2 give X>=DF/3, and X<=DF. The bracket in (8) is at most F^2+mF+hX=O_{m,h}(F^2) there. Thus D^2=O(t), contradiction. So F=O(D). Write delta=F-mD. Then X=D delta+O_{m,h}(D), delta>=-O(1), and the bracket in (8) is O_{m,h}(D(|delta|+1)). If delta is positive and exceeds a sufficiently large constant, X>=D delta/2, giving delta^2<=O((t/D)(delta+1)). Thus delta=O_{m,h}(1+t/D) in all cases. In particular F=mD+o(D) and X=O(D+t)=o(D^2).

For v in T let s_v=|N_G(v) intersect S|, and Z=sum_T(D-s_v). Summing all incidences at T gives

    Z=F+sum_{z notin S}|N_G(z) intersect T|
     <= F+X+mt = O(D+t)=o(D^2).                               (9)

We also need e=o(D), not just F~mD. For v in T with s_v>0, all its leave neighbors lie in T by (2). Other deficient vertices sharing a common neighbor in S with v have total f-weight (m-f_v)s_v: the contributions from distinct S witnesses are disjoint by C4-freeness. They are disjoint from v and from its leave neighbors. If l_v=|N_L(v) intersect T| and E_v=sum_{w in N_L(v) intersect T}(f_w-1), then

    E_v <= F-f_v-(m-f_v)s_v-l_v
        <= F-mD+m+(m-f_v)(D-s_v)
        <= F-mD+m+m(D-s_v).

The last inequality holds also for s_v=0, since E_v<=F. By symmetry sum_T E_v=sum_T (f_v-1)l_v. On good vertices with s_v>0 and f_v>=2, l_v>=2(D-1)-m, by (2). The other terms are nonnegative. If c=|{v in T:s_v=0}|<=Z/D, we get the prior global excess-deficit bound

    (2(D-1)-m)(e-(h-1)c) <= b(F-mD+m)+mZ.                    (10)

Here b<=F=O(D), the right side is o(D^2), c=o(D), and 2(D-1)-m~2D. Thus e=o(D), and more quantitatively e=O_{m,h}(1+t/D). This proof explicitly distinguishes deficient vertices with no neighbor in S.

## Finish the contradiction via exact covers

Choose a=D/(4m) in the finite transfer, and retain the ordinary deficient vertices with s_v>=D-a. The omitted count p is at most e+4m Z/D=o(D), by (9),(10). Therefore b'=b-p=F-e-p=mD+o(D); s'>=|S|-Dp=D^2-o(D^2); and for every retained vertex its column degree after the S-row deletion is at least s_v-p, by pairwise unique codegrees. In particular sigma>=(1-1/(4m))D-o(D)>0.

It follows that

    D(b'-m sigma) <= D^2/4+o(D^2) < s'

for all sufficiently large D. Thus the retained leave is an actual disjoint union of m cliques, and simultaneous extension (5) applies. But

    2b'-F-D(m-1) = D+o(D) > 0,

contradicting (5). This proves (A) by the sequential characterization of a uniform positive lower bound. No small-rank hypothesis was used.

Every column of L+Q has at most Lambda+1 nonzero entries, where Lambda=max ell<=N-1-(D-h)(D-h-1)<=2hD. A column basis covers every nonzero row, and every leave nonisolate gives a nonzero row over every field. Hence t<=(Lambda+1)rank_K(L+Q). Equation (A) gives the claimed linear rank lower bound, with uniform constants. The adjacency-square diagonal-shift version loses at most one rank, since A^2=J+diag(g-1)-L.

## Every exact Ramsey lower-boundary order

Fix k>=1 and take n=(d+k)^2, N=n+d=d^2+(2k+1)d+k^2. C4-freeness and minimum degree >=d give D(d-1)<=N-1 and Lambda+1<=N-d(d-1). Thus for sufficiently large d, D<=d+2k+2 and Lambda+1<=(2k+3)d. If t=o(N) along any sequence, there are more than D+1 leave isolates. The G16 isolate commutator implies an isolate is adjacent to every higher-degree vertex; if there is only one maximum-degree vertex, there are at most D+1 isolates, and if at least two, there is at most one lower-degree isolate (otherwise two such isolates have two common neighbors). All isolates have even original degree because their neighborhoods are perfect matchings. Consequently S, the set of maximum-degree isolates, has size s>=N-t-1, D is even and m=D(D-1)+1-N>=0. The latter also follows by counting all N-1 vertices with a common neighbor with one z in S.

For completeness, with h_v=|N_G(v) intersect S|, pairwise unique codegrees give sum h_v=sD and sum h_v^2=s(D+s-1). Cauchy-Schwarz with at most N nonzero h_v gives sD^2<=N(D+s-1), equivalently s m<=(N-s)(D-1). Since s~N and D~d, this implies m=o(D). Write D0=d+k+1. At D=D0 we have m=k+1; at D<=D0-1 m<0 for large d, and at D>=D0+1 m>=k+1+2D0, contradicting m=o(D). Hence D=D0, m=k+1, h=k+1. The preceding theorem rules out t=o(N), regardless of the parity (odd D0 was already ruled out). Thus t=Omega_k(N) and rank_K(L+Q)=Omega_k(d) at every exact boundary order. Uniformity follows by contradiction along a sequence, and the rank bound applies over arbitrary fields and diagonals. These are the orders in W103's reduction; no universal nonexistence of graphs has been proved.

## Verification boundary

The attached Python audit tests the exact-cover lemma on exhaustive small incidence systems and larger transversal controls; it tests the finite transfer, extension construction and threshold bound on actual small C4-free graphs and genuine polarity-deletion graphs. The Lean candidate formalizes the finite injection and counting inequalities, not the full graph-level theorem or Furedi's theorem. It requires an actual pinned checker verdict. This is an auxiliary research result, not READY_FOR_PUBLISH for the exact root.
