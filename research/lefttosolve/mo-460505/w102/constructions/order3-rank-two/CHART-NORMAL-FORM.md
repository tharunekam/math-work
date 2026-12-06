# Exact twelve-cell reduction for the residual order-three Jordan type (3,3,1)

Conditional on the regular ternary translation model (2187,3,27). After the complete exclusion of (3,2,2) in ../order3-rank-one/NO-ORDER3-RANK-ONE.md at 4e01cb08ded5f045b8b725c18c44c9a5598dc194, the remaining nonidentity order-three linear symmetry has Jordan type (3,3,1). This is a new independent symmetry lane, not a claim on the reserved constructive intervals.

## Coordinates and quadrangle orbits

Write V=H+J+T with H=F_3^3, J=T=F_3^2, and let iota(x,y)=(x,y,0) embed the last two spaces into H. Put A=iota(F_3^2). An order-three element of type (3,3,1) has action

    g(h,j,t)=(h+iota(j),j+t,t).

Its fixed host H has exactly four short directions Q, a quadrangle. In E=ker(N^2)={t=0}, where N=g-I, no short direction lies outside H: its three distinct g-images are projectively collinear. Every exterior short belongs to a chart t chosen from the four projective representatives of F_3^2. Each has a unique representative with its t equal to that chosen vector. For each chart fix b=(-t_2,t_1); this is independent of t over F_3, since t_1^2+t_2^2 is nonzero for t!=0.

A general invertible linear map on H preserving A has the form (h_A,h_3)->(M h_A+u h_3,s h_3), with M in GL(2,3), u in F_3^2 and s in F_3^*. Extend it to J,T using M on both; this commutes with g. The 864 such maps act on the 234 quadrangles in three orbits. Exact enumeration gives the following representatives, using the ternary encoding 9*h1+3*h2+h3.

| Q | Orbit size | Number of Q directions in A |
|---|---:|---:|
|1,3,9,13|108|2|
|1,3,10,14|72|1|
|1,4,10,13|54|0|

## Exact twelve-cell cap constraints

Each normalized j has a unique expression u*t+v*b with u,v in F_3. The g-orbits are indexed by chart t, cell v, and a label c in H. Their three representatives are

    (c+iota(binomial(u,2)*t+u*v*b), u*t+v*b, t), u in F_3.

Write C_(t,v) for the selected labels. The 108 exterior short directions amount to 36 such orbits, so the twelve cell cardinalities sum to 36.

The complete same-chart conditions are exactly those of the (3,2,2) analysis for three cells on one affine line. In one cell, distinct label differences cannot have direction in Q or [iota(t)], and distinct label triples must avoid sums 0 and -iota(t). For the three distinct cells v=0,1,2, labels must avoid the sums 0,-iota(t)+iota(b),-iota(t)-iota(b). Equal u gives zero correction, and distinct u gives iota(t) plus either signed iota(b). Consequently the independently verified 936 single-line maxima in ../order3-rank-one/BALANCED-FIBERS.md apply after a linear change of H coordinates taking iota(t) to its distinguished a and iota(b) to a vector in the complementary plane. Each chart contains at most twelve labels, or 36 exterior shorts, and each cell at most five labels. In particular at least three charts are nonempty; if one is empty then each of the other three has exactly twelve labels.

For three distinct charts t_i,t_j,t_k, there is a unique projective dependence lambda_i*t_i+lambda_j*t_j+lambda_k*t_k=0, with every lambda nonzero; normalize lambda_i=1. Given cells v_i,v_j,v_k, solve

    sum_l lambda_l * (u_l*t_l+v_l*b_l) = 0.

The map from the three u_l to F_3^2 has rank two and its kernel is the common shift (1,1,1). Thus this equation has exactly three solutions. For every solution define

    F = -sum_l lambda_l*iota(binomial(u_l,2)*t_l+u_l*v_l*b_l).

The value F is independent of the common shift: applying g simultaneously to the three orbit representatives preserves the h-sum when the weighted j- and t-sums vanish. Hence the single cross-chart constraint is

    sum_l lambda_l*C_(t_l,v_l) must avoid F.

F belongs to A. This gives precisely 108 cross-chart ternary relations (four choices of chart triple, 27 choices of cells). A triple cannot use exactly two distinct charts, since a projective relation on the t-vectors with three nonzero coefficients then fails. A triple using H and two exterior points must use the same chart and identical j after normalization, and is excluded by the within-cell Q difference constraint. Thus the displayed same-chart and cross-chart rules exhaust the projective cap condition, including repeated orbit labels. These are not merely a relaxation of that condition. They do not enforce host partition or the ambient Steiner plane axioms.

## Host and fixed-host constraints

The five-dimensional space E contains exactly H as a vector host: any contained host has four shorts all in H, and a distinct host cannot share two short directions with H. Let B be the number of other hosts meeting E in vector dimension two; the other 108-B meet E in dimension one. The exact weighted incidence identity gives

    13+4B+(108-B) = 121+3 W(H),

so B=W(H). The sum of weights of the four H shorts is W(H), and the number of other hosts meeting H in a short equals 3B. In particular B<=36 (indeed 3B<=108).

Every g-fixed host other than H is a three-dimensional invariant space with restriction an order-three element of the local cyclic linear automorphism group (../PROJECTIVE-TRIANGLE.md). It cannot be fixed pointwise because the ambient fixed space is H. Its restriction has a single Jordan block of size three, so its t-projection has rank one and it is spanned by x,Nx,N^2x for x outside E. The unique fixed line of the restriction is [N^2x]=[iota(t)]. That line is short: in the local triangle normal form the cyclic order-three map permutes the three triangle vertices with compatible oriented signs, so its fixed eigenvector has all three coordinates nonzero and lies off the support sides. Thus a fixed host in chart t requires [iota(t)] in Q.

In chart t the E-intersection of such a host is span{iota(t),(iota(j),t,0)} in (h,j,t) coordinates, with j=u*t+v*b for the chosen x. It depends only on v, so at most one fixed host per cell v can occur (distinct hosts cannot share a two-dimensional intersection). For the H-short s=[iota(t)] the number d(s) of containing hosts is 1 mod 3 by the integral weight formula. g acts on these hosts in orbits of length one or three, and the fixed hosts through s comprise H and the fixed hosts of that chart. Consequently the number r_t of fixed hosts outside H in a chart is either zero or three, not one or two. It is zero if the chart direction is not a short in H. If r_t=3 all three cells of that chart are nonempty, since the fixed host has three exterior shorts forming a g-orbit. This yields at most six fixed hosts outside H, and zero in the Q intersect A empty case.

For each of the four six-dimensional hyperplanes U_t={t in span(t)}, the contained-host number a_t is therefore 1 mod 3. All B hosts meeting E in dimension two are contained in exactly one U_t, since the t-projection has rank one; all other outside hosts have rank two and are contained in none. Hence sum_t a_t=4+B. It follows that W(H)=B is divisible by three. In terms of the chart label count L_t, U_t has 4+3L_t shorts and the previous hyperplane capacity inequality gives

    4+3L_t+7a_t <= 146,   a_t=1 mod 3,   sum_t (a_t-1)=W(H).

These constraints hold independently of any sampled Bose embedding.

## Verification and limits

The standard-library Python verifier verify-normal-form.py was executed with exit zero. It constructs the parabolic group and its quadrangle orbits, verifies 120 same-chart correction checks, and checks all 108 cross-chart relations by enumerating all 27 u-triples. Every dependence has exactly three solutions, all common shifts, and each correction is unique. Source commit 9d513090822d3f69862f635f5fda0564c9c4cf1c, Git blob c4b5c54eb3b41e35f37987424947047fec84d892 matches the executed local bytes, SHA256 b96b59fb40e58a4eace416a4cd62e31280b07e5ff031cff18090730fcd641f19. The derivation of the correction identity is independent of that enumeration.

This is a finite exact cap reduction and an additional incidence restriction, not an exhaustive solution of the twelve-cell search. The rank-two Jordan type and the unrestricted existence problem remain open. No new Lean verdict or upstream root submission is asserted.
