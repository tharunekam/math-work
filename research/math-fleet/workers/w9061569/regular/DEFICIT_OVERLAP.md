# Weighted co-neighbor overlap at bounded projective deficits

Independent auxiliary research for Erdős 552(ii). W18/G16's adjacency-square commutator and the preceding multi-extension weighted moment and extension bounds (4573ceecdd16f13a698216cdb42f7007cfbe0bd9) are inputs, not new discoveries. W103's rounded cut and spanning-factor work remain separate. No literature-priority claim or root proof is made.

## Statements

Fix positive integers m,h. Let G be a simple C4-free graph of maximum degree D, minimum degree at least D-h and order N=D(D-1)+1-m. Let A be its adjacency matrix, L its zero-codegree leave, f_v=D-deg(v), T={v:f_v>0}, F=sum f, e=sum_{v in T}(f_v-1). For every field and every diagonal matrix Q, write r=rank(L+Q).

**Theorem.** Along any sequence with D tending to infinity and r=o(D), for each fixed integer j>=2 with j²>=m,

    |{v:f_v=j}| = o(D).

For j²>m the bound strengthens to O_{m,h}(r+1) along such a sequence. In particular, when 1<=m<=4, all extra degree deficits satisfy e=o(D). Combining this with the previous multi-extension theorem gives, without any assumption on e,

    rank(L+Q) = Omega_{m,h}(sqrt D)    (1<=m<=4).

All field and diagonal choices are uniform. For any fixed m>=5, if r=o(sqrt D), then liminf e/D>=1/4 by the preceding theorem, and all but o(D) of this extra deficit mass must be carried by classes 2<=j<sqrt(m). This does not rule out high-rank witnesses or prove the Ramsey root.

## Exact finite weighted overlap certificate

Assume D>m+1 and define S={v:f_v=0, deg_L(v)=0}, s_v=|N_G(v) intersect S|. Fix j>=2 and a set U of vertices with deficit j and s_v>0. For a in U let

    B_a = union over z in N_G(a) intersect S of ((N_G(z) intersect T) minus {a}),
    w_a = sum_{v in B_a} f_v, W=sum_{a in U} w_a.

For distinct a,b in U put eta_ab=1-L_ab, I_ab=sum_{v in B_a intersect B_b} f_v. Let I=sum_{a!=b} I_ab and P=sum_{a!=b} eta_ab, both ordered sums. Then

    w_a=(m-j)s_a,                                      (2)
    I_ab <= (m-2j+1-eta_ab)s_a+j-1+eta_ab,             (3)
    W² <= F(W+I),                                     (4)
    sum_a sum_{v in B_a intersect U} f_v <= jP.        (5)

Writing W_out for the total weight of B_a minus U, one also has

    W_out² <= (F-j|U|)(W_out+I).                       (6)

If m<2j-1, necessarily |U|<=1; if j>m, U is empty.

Proof: A²=J+diag(g-1)-L gives ell_v=(D-1)f_v+(Af)_v-m. Hence (Af)_z=m for z in S. The commutator AL-LA at z,b gives (AL)_zb=f_b(1-A_zb) since L_z=0 and g_z=D. For fixed a, the sets N_G(z) intersect T minus {a} for z in N_G(a) intersect S are disjoint: otherwise two different common neighbors of a and some other vertex form C4. Each block has weight m-j, proving (2). For z not adjacent to b, exactly j vertices of N_G(z) are leave neighbors of b. If a is one of them, at least j-1 of the remaining block are leave neighbors; otherwise at least j. These vertices cannot belong to B_b (membership means positive original codegree with b), and each has weight at least one. This yields the bound m-2j+1-eta_ab per block. At most one z is also adjacent to b, by C4-freeness; such a block contributes at most m-j instead, proving (3), including the additive term. If m<2j-1, two members a,b of U would imply 2j>m so a's S neighbor cannot neighbor b, and the block would require negative remaining weight, a contradiction. The case j>m follows from (Af)_z=m.

For v in T put c_v=number of B_a containing v. Then sum f_v c_v=W and sum f_v c_v²=W+I. Weighted Cauchy-Schwarz gives (4). Membership b in B_a implies eta_ab=1, so (5) follows because every b in U has weight j. Applying the same Cauchy-Schwarz inequality on T minus U and using its pair intersections <=I gives (6).

## Passage to the low-rank regime

The number t=N-|S| of nonisolates is O_h(Dr), since ell_v>0 on T, Lambda<=2hD for large D, and a column basis of L+Q covers all nonzero rows. The weighted moment estimate from the preceding multi-extension proof does not use its small-e hypothesis. For clarity set b=|T|, F_i=sum f_v^i, x_v=(Af)_v on T, y_v=(Af)_v-m on V minus T, X=sum_T x + sum_{V minus T} y, Y=sum y. Then

    X=DF-F_2-m(N-b),
    X²<=t[F²+mF-F_3-sum_T f_v x_v+hY-m²(N-b)].

Indeed ||Af||²=F²+(D-1)F_2-F_3-f^T L f, and f^T L f >=(D-1)F_2-mF+sum_T f_v x_v-hY by counting leave edges crossing T. Subtract the m² contributions at maximum-degree vertices, then apply Cauchy-Schwarz to at most t nonzero terms. With r=o(D), t=o(D²). If F>=2mD, X>=DF/3 for sufficiently large D, and the bracket is O(F²), a contradiction. Thus F=O(D). Writing delta=F-mD gives X=D delta+O(D), delta>=-O(1), and the bracket is O(D(|delta|+1)); for delta above a fixed constant the inequality implies delta=O(t/D+1). Consequently

    F=mD+O(r+1), X=O(D(r+1)).

The exact identity sum_{a in T}(D-s_a)=F+sum_{z not in S}|N_G(z) intersect T| now shows that this sum is O(D(r+1)), because the second term is at most X+mt. Thus for each fixed epsilon>0 only O((r+1)/epsilon) deficient vertices have s_a<(1-epsilon)D. Taking epsilon=sqrt((r+1)/D) gives an exceptional set of size o(D) and uniform s_a/D=1-o(1) outside it.

Suppose a deficit-j class has size Omega(D) along a subsequence. Pass to a further subsequence with |U|/D tending to alpha>0, where U consists of its nonexceptional vertices. The case m<2j-1 is already impossible. Otherwise write c=m-2j+1>=0, p=P/|U|². By (2), W/(|U|D) tends to m-j. Sum (3) and use (4) to obtain

    (m-j)² <= m(c - lim p)

along a subsequence where p converges. The reason is that W/(|U|²D) tends to zero, s_a/D tends uniformly to 1, and the bounded additive terms in (3) disappear after division by |U|²D. The algebraic identity (m-j)²-mc=j²-m immediately contradicts j²>m. More quantitatively for strict inequality choose a sufficiently small fixed epsilon so (m-j)²(1-epsilon)²>mc; applying (4) to the vertices with s_a>=(1-epsilon)D then bounds their count by a constant, since F/D=m+o(1) and (3) gives I_ab<=cD+j. The discarded count is O(r+1), proving the strengthened bound. (If m<2j-1 there is at most one nonexceptional vertex instead.)

At the equality j²=m, the same inequality forces p tending to zero. By (5), W_out/(|U|D) still tends to m-j, since jP=o(|U|²)=o(|U|D). But (6) with (3) now yields

    (m-j)² <= (m-j alpha)c < mc=(m-j)²,

where c=(j-1)²>0. This contradiction handles the exact square threshold without assuming equal class sizes or equitability. It establishes the theorem for all j²>=m.

For m<=4 every integer j>=2 satisfies j²>=m. Since h is fixed, e=o(D) under r=o(D). If the claimed unconditional Omega(sqrt D) bound failed, a subsequence with r=o(sqrt D) would eventually have e<=D/8, contradicting the previous multi-extension theorem. Its external input is Furedi's bound ex(D(D-1)+1,C4)<=D²(D-1)/2 for D>=15, cited in He-Ma-Yang, arXiv:1912.00986. The same subsequence reasoning establishes uniformity across fields and diagonals. The adjacency-square identity transfers this lower bound minus one to A² minus any diagonal matrix.

## Exact target scope

At n=(d+k)², N=n+d, the resonant maximum D=d+k+1 corresponds to m=k+1, h=k+1. Thus for k=1,2,3 this removes the extra-deficit restriction on the earlier sub-square-root rank exclusion; it does not rule out rank Omega(sqrt D). At other bounded deficits the theorem rules out linearly abundant deficit classes at or above sqrt(m), but not lower classes. The regular prime-band problem and root are still open. The graph-level argument is mathematical, not kernel-formalized; the Lean candidate covers three scalar endgame identities/inequalities only.
