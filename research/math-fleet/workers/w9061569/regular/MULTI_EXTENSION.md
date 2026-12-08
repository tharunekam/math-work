# Multi-vertex extension at bounded projective deficits

Independent auxiliary research for Erdős 552(ii), not a canonical solution or claim of literature priority. W18/G16's adjacency/leave commutator and isolate union bound (fa322bf5ca5e5d0841f0b458ea85a2664e91ed42) and W103's rounded cuts retain their attribution. This extends the preceding one-vertex extension to simultaneous extensions at all fixed positive deficits.

Fix m,h>=1. Let G be loopless simple C4-free, order N=D(D-1)+1-m, maximum degree D, minimum >=D-h. Write A for adjacency, L for zero-codegree leave, f=D1-g, T={f>0}, H={f=0}, T1={f=1}, F=sum f, F_j=sum f^j, b=|T|, e=F-b. S consists of degree-D leave isolates, s=|S|, t=N-s. For any field K and diagonal Q let r=rank(L+Q). If e<=D/8, uniformly over fields and diagonal completions r=Omega_{m,h}(sqrt D). More generally along any sequence r=o(sqrt D) one necessarily has liminf e/D>=1/4. The theorem applies for m>=2, not just the prior shifted-projective case m=1. It is not a universal nonexistence theorem.

Assume D>m+1. Write x=(Af)|T, y=(Af)|H-m, X=sum x+sum y, Y=sum y. The exact leave degree is ell=(D-1)f+Af-m. Thus y>=0 and every low vertex is nonisolated, so S is all isolates. Define W=sum_{v outside S} binom(|N_G(v) intersect T|,2). Then

  X=DF-F_2-m(N-b).
  X² <= t [F²+mF-F_3-sum_T f_v x_v+hY-m²(N-b)].
  2W <= F²+mF-F_3-sum_T f_v x_v+hY-m²s.

Proof: A²=J+diag(g-1)-L gives ||Af||²=F²+(D-1)F_2-F_3-f^T L f. For v in T the sum of f over its leave neighbors is at least ell_v minus its number of high leave neighbors. Multiplication by f_v and summation gives f^T L f >= (D-1)F_2-mF+sum_T f_v x_v-hY, because the total crossing leave count is at most Y. Subtract m²(N-b) and drop 2mY to bound sum x²+sum y², with at most t nonzero entries. Cauchy yields the second inequality. The unweighted T-neighbor count is at most Af, so 2W<=||Af||²-m²s, giving the third.

Assume s>De. Choose z in S avoiding all neighbors of deficit >=2: at most e such vertices each has at most D neighbors. Then (Af)_z=m, so its deficient neighbor set R_z consists of m members of T1. Put T1*=T1 intersect N_G(S), b*=|T1*|. For w in S and v in T1 the isolate commutator is |N_G(w) intersect N_L(v)|=1-A_wv. For any high vertex a the commutator gives zero intersection of its leave neighbors with N_G(w). Thus each v in T1* has no high leave neighbors. The m sets C_a={v in T1*: v=a or L_va=1}, a in R_z, partition T1*: the commutator with z gives exactly one such a for each v. The same commutator for each center a shows every w in S has at most one original neighbor in C_a. Every pair in C_a with a common original neighbor thus has its unique witness outside S. If K_a is the graph of these pairs, sum |E(K_a)|<=W.

For any integer l>=1 put R=sum_a rank_K(J_a-(L+Q)[C_a]) <= m(r+1). Remove within-block vertices of K_a degree >=l, at most floor(2W/l) altogether. The remaining principal submatrix has column support at most l including diagonal. A column basis covers all its nonzero rows, so at most lR further vertices have within-block common-neighbor edges. Delete these to get disjoint sets I_a with no internal pairs having an old common neighbor and total size >=b*-floor(2W/l)-lR.

Adjoin m independent new vertices with neighborhoods I_a. A C4 with one new vertex requires a forbidden old common neighbor, and one with two new vertices requires shared neighbors of two disjoint I_a; neither occurs. The extended order is D(D-1)+1, total degree DN-F+2sum|I_a|. Füredi's bound gives total degree <=D(D(D-1)+1)-D for D>=15 (He–Ma–Yang, Some Exact Results on 4-Cycles: Stability and Supersaturation, Theorem 1.1, https://global-sci.org/intro/article_detail/auth/21336.html). Therefore 2sum|I_a|<=D(m-1)+F and the exact finite certificate is

  2b*-D(m-1)-F <= 2 floor(2W/l)+2lR.       (4)

Asymptotics: suppose r=o(sqrt D). The sparse-column cover gives t<=(Lambda+1)r=O_h(Dr), since Lambda<=2hD. Thus s~D². If e<=D/8 (or e<=cD for any fixed c<1/4), s>De. G16's union estimate says u=|V\N_G(S)| obeys u(s+D-1)<=(N-s)(D-1)-sm, giving u=O(r). Also b*>=F-2e-u.

The first moment identity gives X=DF-mD²+O_{m,h}(F+D). The bracket in the second moment bound is at most F²-m²D²+O_{m,h}(F+D+X). If F>=2mD then X>=DF/3 and X=O(DF) for large D, and the bracket is O(F²); X²<=t O(F²) contradicts t=o(D²). Thus F=O(D). With delta=F-mD, X=D delta+O(D), so delta>=-O(1); the bracket is O(D(|delta|+1)). For sufficiently large positive delta, X>=D delta/2, yielding delta²<=O((t/D)(delta+1)). Hence F=mD+O(r+1), X=O(D(r+1)). The third moment bound gives W=O(D(r+1)). Consequently the left side of (4) is at least F-D(m-1)-4e-2u >=D/2-O(r+1) when e<=D/8. Choose l=ceil(sqrt D). Its right side is O((r+1)sqrt D)=o(D), contradiction. The same argument with c<1/4 gives liminf e/D>=1/4 along any sub-square-root-rank sequence. This sequential proof gives the uniform positive constant in the stated theorem. The A² arbitrary diagonal shift consequence follows by subtracting J of rank one.

At d=D-h, n=N-d=(D-1)^2+h-m, h>=k+2 places these orders inside (d+k)^2<=n for large D. At the exact lower boundary n=(d+k)^2, D=d+k+1 even, m=k+1, the theorem handles the resonant small-extra-deficit profiles. It leaves all high-rank or large-extra-deficit cases unresolved. No root proof or publication request.

Audit: 1,253 atlas entries considered, 17 qualifying graphs plus 48 genuine polarity-deletion controls, 195 exact moment checks, 90 isolate partitions, 6,024 rational/modular rank-budget checks, 252 actual extension-bound checks, all passed. None attained a positive extension gap; this limitation is explicit. Lean candidate consists of three scalar lemmas, not a graph-level formalization. The local detailed proof and audit hashes are recorded separately. 
