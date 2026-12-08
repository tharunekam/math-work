# Sharp obstruction to the zero-curvature-subspace approach in the intermediate rank window

Proposed isolated W163 handoff, parent c0c3958b76c5321ef910e8f6415a07044b814351. Generation 17 remains live (CONTROL revision 5051, expiry 2026-12-08T14:34:55.644Z), with no distinct offered helper scope visible on this task. Do not change ownership or the live checkpoint. This is a different question from the earlier high-rank cut theorem: can every intermediate-rank curvature tensor be killed on a subspace of dimension comparable to sqrt(m)? The answer is no. This does NOT establish a small monochromatic clique bound, and does not decide Erdős 161(i).

## 1. Model and theorem

Let V=F2^m, W=exterior^2 V, and E=F2^(2r) with its standard nondegenerate alternating symplectic pairing < , >. Draw a uniform linear F:W->E (independent uniform vector on each exterior basis edge), and define
    B(z,z')=<F(z),F(z')>.
B is alternating, of wedge-matrix rank at most 2r. Let T_B and U_B be exactly those of adaptive-quadratic-cut/ANALYTIC_RANK.md:
    T_B(s,u,v,x)=B(x wedge v,s wedge u)+B(u wedge v,s wedge x),
    U_B(s,u,v,(x,y))=T_B(s,u,v,x)+T_B(s,v,u,y).
Write z(B) for the maximum dimension of a linear H <= V on which T_B vanishes identically on H^4.

If r->infinity and r=o(m), then with probability tending to one,
    z(B)=Theta(max(m/r,m^(1/3))),
    AR(U_B)=(6+o(1))*r,
    PR(T_B)<=4r.
All constants in the dimension estimate are absolute. In particular r=floor(m^(2/3)) gives genuine intermediate analytic rank, but z(B)=Theta(m^(1/3))=o(sqrt(m)). The same bound on z applies to translated affine subspaces in the translation-invariant direction-plane template.

This disproves the proposed uniform intermediate-rank inverse theorem "curvature symmetry alone forces a zero-curvature sqrt(m)-subspace". It also demonstrates that the two existing approaches sqrt(AR) and m/PR cannot simply be combined with a stronger zero-curvature restriction theorem to reach the square-root scale. The new target must exploit nonzero-curvature restrictions or a different Ramsey mechanism. It is not a counterexample to the Ramsey scale itself.

## 2. Canonical gauge and deterministic lower bounds

Write b(a,b,c,d)=B(a wedge b,c wedge d), and
    omega(a,b,c,d)=b(a,b,c,d)+b(a,c,b,d)+b(a,d,b,c).
The sum is four-linear, invariant under all permutations (they permute the three pairings, using symmetry of B), and zero when two inputs agree: the term pairing the equal inputs is zero, and the other two cancel. Thus omega is an alternating four-form. It induces an alternating bilinear form Omega on W by Omega(a wedge b,c wedge d)=omega(a,b,c,d); alternation on all W follows by expanding in the exterior basis (diagonal terms zero, off-diagonal terms cancel). Put C=B+Omega. Then
    C(s wedge v,u wedge x)=T_B(s,u,v,x).
Consequently T_B vanishes on H^4 iff C vanishes on exterior^2 H x exterior^2 H. This uses no division by 2 or 3. In particular a gauge transformation B->B+Omega' by any four-form does not change C, since its three pairings agree and their sum equals it over F2.

A first lower bound uses the 2r alternating bilinear coordinates of F. Starting with an F-isotropic d-dimensional H, requiring F(v wedge e_i)=0 for every basis vector of H costs at most 2rd linear conditions. If m>(2r+1)d, the solution space contains a vector outside H; F(v wedge v)=0 automatically. Extend greedily to dimension at least ceil(m/(2r+1)). On this space B, and hence T_B, is zero.

A second bound works for every B, with no feature representation. Given a C-isotropic d-space H, take a linear complement D of dimension m-d. For v in D impose the d*binom(d,2) linear equations
    C(v wedge e_i,e_j wedge e_k)=0 (j<k)
and binom(d,2) quadratic equations
    C(v wedge e_i,v wedge e_j)=0 (i<j).
These suffice for the enlarged space, since exterior^2(H+F2 v) has the old wedge basis and the d new vectors v wedge e_i, and C is alternating symmetric. The sum of polynomial degrees is at most (d+2)binom(d,2). If m-d exceeds this number, elementary Boolean Chevalley-Warning gives an even number of common zeros in D: expand the product of (1+equation), of degree less than dim D, and sum mod 2 over the cube; each monomial omits a variable. Zero is a solution, so another exists. The chosen nonzero v lies outside H. Thus one may reach dimension Omega(m^(1/3)) for every alternating B, independently of r. Together these are the deterministic lower bound on z(B).

## 3. Four-block probability upper bound (the key new obstruction)

Fix any d=4l dimensional H and an ordered basis divided into four blocks A,B0,C0,D, each of size l (B0 denotes a block, not the polar form). For any four basis vectors a in A,b in B0,c in C0,d0 in D, T_B(a,b,d0,c)=0 implies
    <F(a wedge b),F(c wedge d0)> = <F(a wedge c),F(b wedge d0)>.
All l^2 feature labels on A x B0 are independent of every label on the other three displayed block-pairs, since they are distinct exterior basis edges. Condition on ALL labels except A x B0. Let R be the span rank of the l^2 labels F(c wedge d0). For each of the l^2 remaining independent labels F(a wedge b), the displayed equations impose R independent affine-linear constraints or are inconsistent: nondegeneracy of the symplectic form identifies E with E*. Therefore their joint conditional probability is <=2^(-R*l^2).

Let L=l^2 and t=min(r,floor(L/4)); assume l>=4. The probability R<t is at most 2^(2rt)*2^(-(2r-t)L), since every subspace of dimension less than t lies in a t-space and the number of t-spaces is bounded by the number of ordered t-tuples in E, namely 2^(2rt). Since t<=r and t<=L/4, the exponent is <= -rL/2. On R>=t the preceding conditional bound is <=2^(-tL). Hence
    Pr[T_B|H^4=0] <= 2^(1 - min(t,r/2)*L)
                     <= 2^(1 - min(r/2,L/8)*L).
The second inequality uses floor(L/4)>=L/8 for L>=16. Uniformity of F on the exterior basis of H follows by extending the chosen basis to V and using invariance under invertible basis change.

There are at most 2^(4ml) subspaces of dimension 4l (count all ordered 4l-tuples). Choose
    l=ceil(max(16m/r, (64m)^(1/3), 4)).
Then (r/2)l^2>=8ml and l^4/8>=8ml. Whenever 4l<=m, the union bound is <=2^(1-4ml). Larger zero-curvature subspaces would contain one of dimension 4l. For r->infinity and r=o(m), 4l<=m eventually, and z(B)<4l=O(max(m/r,m^(1/3))) with overwhelming probability. This proof deliberately allows arbitrary nonzero four-form gauges: it does NOT assume F itself vanishes on H or even that B vanishes on H. Hence it excludes all graph reductions furnished by the exact zero-tensor characterization in the prior worker note.

## 4. Analytic rank genuinely lies in the unresolved window

Set h=2r. For any s, the linear map u->F(s wedge u) has rank <=h. Given u in its kernel, v can be chosen in the simultaneous kernel of F(s wedge v), F(u wedge v), of codimension <=2h. Then all three feature labels vanish and U_B(s,u,v,-) is zero. Consequently bias(U_B)>=2^(-3h), so AR(U_B)<=3h=6r deterministically.

Conversely take independent s,u,v and complete to a basis. Write a=F(s wedge u), b=F(s wedge v), c=F(u wedge v). These are independent uniform h-bit labels. The two linear forms in the last arguments in the prior note are
    Lx(x)=<F(x wedge v),a>+<c,F(s wedge x)>,
    Ly(y)=<F(u wedge y),b>+<c,F(s wedge y)>.
On x=y equal to a complementary basis vector, the three labels p=F(x wedge v), q=F(u wedge x), w=F(s wedge x) are independent uniform; the two linear equations on (p,q,w) have coefficient rows (a,0,c) and (0,b,c), using the symplectic identification. Their exact rank is 0,1,2 according as the number of nonzero elements among a,b,c is 0,1,>=2. Indeed if both rows nonzero, equality would require a=b=0, leaving only c. The equations on the original three basis directions require precisely <a,b>=<a,c>=<b,c>=0 (direct substitution). Thus for each independent triple the exact expected probability of U_B(s,u,v,-)=0 is
    2^(-3h) [1 + 3(2^h-1)2^(-(m-3))
      + (P_h-1-3(2^h-1))2^(-2(m-3))],
where P_h counts ordered pairwise symplectic-orthogonal triples of feature labels. For completeness
    P_h=2^h+(2^h-1)2^(h-1)
        +(2^h-1)[2*2^(h-1)+(2^(h-1)-2)*2^(h-2)].
To count it, split on a=0 or a!=0; for the latter split b=0,a versus b independent of a in a-perp; then c ranges in the orthogonal complement of their span. No complement labels overlap, and linearity means basis tests suffice.

In particular the expected probability is <=2^(-3h)+2^(-(m-3)). A uniform ordered triple (s,u,v) fails independence with probability <=7*2^-m. Thus E_F bias(U_B)<=2^(-3h)+15*2^-m. For h=o(m) and h->infinity Markov shows that for any fixed epsilon>0,
    Pr[AR(U_B)<(3-epsilon)h] <= 2^(-epsilon*h)*(1+15*2^(3h-m)) -> 0.
Combined with the deterministic upper bound, AR(U_B)=(3+o(1))h. Finally symplectic pairing expands into 2r products of linear coordinate functionals, each term of T_B into a product of two bilinear factors on complementary pairs of slots, so PR(T_B)<=4r. (Likewise PR(U_B)<=8r by expanding the two copies.) This conclusion does not rely on Chen-Ye or any analytic/partition-rank comparison.

## 5. Consequence and next step

For r=floor(m^(2/3)), the two previous guarantees only reach order m^(1/3): the direct high-analytic-rank cut argument yields order sqrt(AR); the zero-curvature graph reduction cannot access dimension larger than O(m^(1/3)), even choosing the best possible subspace and gauge. The latter is a limitation of that proof strategy, not a bound on all monochromatic sets in the model. Curvature symmetry is present exactly, not just approximately. The candidate ensemble is an explicit test case for a new nonzero-curvature restriction argument. Its four-block conditional rank mechanism also suggests studying low wedge-rank curvature via feature edge labels, rather than attempting to kill all feature interactions.

Related prior work: Youming Qiao, Turan and Ramsey Problems for Alternating Multilinear Maps, Discrete Analysis 2023:12, DOI 10.19086/da.84736 (alternating bilinear maps, isotropic subspaces); Gow and Quinlan, On the vanishing of subspaces of alternating bilinear forms, DOI 10.1080/03081080500361264; Liu, Qiao, Tang, Zhang, The planted tensor problem over finite fields, arXiv:2609.31256 (random alternating map isotropic spaces). Those concern ordinary feature-isotropic spaces; the four-block argument here permits the much weaker four-form gauge condition. External priority of this exact result is not established. No root checker or official submission. Lean candidates and finite audits are only support for the analytic argument, not a kernel proof of it.
