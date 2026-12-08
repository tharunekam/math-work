# Deterministic anchor selection eliminates the uniform joint-rank hypothesis

Proposed disjoint research handoff for Erdos161.erdos_161.parts.i, from live worker checkpoint 8bad5b421d4bda448bc2b6a6c281f9f5a2ee8052 (generation 18). The registry at inspection (revision 5094) recorded a live lease expiring 2026-12-08T17:05:14.870Z, with no offered related helper scope. No second root claim, live branch write, or registry change. This extends relative-feature-cuts/TWO_COLOR_REPAIR.md, whose proof required both scalar rank distance and uniform joint-map rank. The latter condition can be discarded deterministically by selecting all anchors from a rank-good direction span.

## 1. Main theorem

Let V=F2^m and E=F2^h with a nondegenerate alternating pairing, h even. Let F: exterior^2 V -> E be ANY linear feature map. Write

    M_lambda(x,y) = <F(x wedge y),lambda>,
    R = min_(lambda != 0) rank(M_lambda).

As R tends to infinity, suppose

    100 sqrt(R) <= h <= R/16.

For every quadratic Q on exterior^2 V with polar form B(z,z')=<F(z),F(z')>, every symmetric binary pair switch g (arbitrarily dependent on F and Q), and every X subset V with |X| >= 2^(m-R/64), the triple coloring

    C(a,x,y)=Q((a+x) wedge (a+y))+g(a,x)+g(a,y)+g(x,y)

on X has an affine-independent monochromatic set of size >= sqrt(R)/20 for all sufficiently large R. No probability or joint-map rank hypothesis is needed. Only one color is guaranteed.

In particular, if R>=rho*m for a fixed rho>0 and h is in this window, the diagonal quadratic-exponent scale cannot be improved by this model. The theorem also excludes deterministic exceptional maps with arbitrarily poor joint ranks on specially chosen subspaces, as long as their scalar rank distance is large enough.

## 2. Rank-good extension lemma

Let J(D) be the subspace of V* spanned by M_lambda(s,-) for s in D, lambda in E. It is the dual image of the joint profile map z -> (F(s_i wedge z))_i for any basis s_i of D, so dim J(D)<=h dim D. Fix a positive integer d. Call a linear subspace A good if dim J(D)=h dim D for every D<=A with dim D<=d. The zero space is good.

If A is good and dim A=p, all but at most

    2^p + d * 2^(m-R+(p+h)d)                        (1)

vectors v in V extend A by one dimension to another good subspace. The first term accounts for v in A. For v outside A, a new j-dimensional D<=A+<v> not contained in A has D0=D intersect A of dimension j-1, and D=D0+<v+u> for some u in A. By goodness, dim J(D0)=h(j-1). The added map lambda -> M_lambda(v+u,-) has injective composition into V*/J(D0) iff

    M_lambda(v+u,-) not in J(D0) for every lambda != 0.       (2)

This is just the full-dimension criterion for the image of a map from E into a quotient. For fixed D0,u,lambda, the linear map v -> M_lambda(v,-) has rank at least R. Its inverse image of the (possibly translated) subspace J(D0) has at most 2^(m-R+h(j-1)) elements. (Each nonempty fiber has size <=2^(m-R), and there are at most 2^(h(j-1)) target values.) There are at most 2^(p(j-1)) choices of D0, by counting ordered generating tuples, at most 2^p choices of u, and fewer than 2^h nonzero lambda. Summing the union bound for 1<=j<=d proves (1). This argument is valid for all F, including F with many global joint-map rank failures.

An affine-independent list P with first point a0 has direction span A=<a+a0 : a in P>. Choosing a new point outside a0 plus the bad vectors in (1) preserves affine independence and goodness of the direction span. At every future repair, the sum of a nonempty even subset of P belongs to A. Thus selecting a good direction span suffices for the entire repair algorithm, even when repairs and anchor deletions are adaptive.

## 3. Relative cut with scalar rank distance only

Let U be a reservoir with |U|>=2^(m-R/32), p_s(x)=F(s wedge x), and C_s(U)=Pr_{x,y uniform in U}[p_s(x)=p_s(y)]. For an even nonempty anchor subset S with s=sum S!=0, expansion of the quadratic Q gives, after removing vertex signs and the cancelling g(x,y),

    prod_(a in S)(-1)^C(a,x,y)
       = vertex signs * (-1)^[<F(x wedge y),p_s(x)+p_s(y)> + L(x,y)],

where L is the polar bilinear form of the quadratic correction H(x+y). The identity follows from (a+x) wedge (a+y)=x wedge y+a wedge(x+y) and the defining polarization of Q; see the preceding relative-cut proof.

For profile blocks a,b the kernel is (-1)^(M_(a+b)+L). At most one lambda can satisfy rank(M_lambda+L)<R/2, since the difference of two such forms would have rank <R, contradicting rank distance. For any lambda the block probability Pr[p_s(x)+p_s(y)=lambda] is <=C_s(U) by Cauchy-Schwarz. Every other block has normalized ambient L2 operator norm <=2^(-R/4), from bilinear-character orthogonality. Summing block tests by Cauchy-Schwarz gives

    cut_U(prod K_a) <= C_s(U) + 2^(h-R/4) * 2^m/|U|
                   <= C_s(U) + 2^(-5R/32).                 (3)

Here cut_U means supremum of the normalized correlation against two vertex functions of absolute value <=1; vertex signs preserve it. The estimate is deterministic and uniform over all Q,g,U. In particular, for delta=2^(-sqrt(R)), if C_s(U)<=delta, (3) is <=2 delta for large R.

## 4. Rank-good two-color focusing with repair

Set d=floor(R/(4h)), Pmax=floor(sqrt(R)/8), delta as above. Thus d>=4, hd<=R/4, hd>=R/4-h>=3R/16, d<=sqrt(R)/400. Begin U=X, two empty anchor groups A0,A1, and global list P empty. Maintain the monochromatic groups and common-reservoir constraints from TWO_COLOR_REPAIR.md: each group Ab is monochromatic in bit b and every x in U completes every pair from Ab to bit b. U is disjoint from P; P retains ALL added anchors, even those later deleted from a group. NEW invariant: P is affine-independent with a good direction span in the sense of Section 2.

Write A=A0 union A1, t=|A|. Before adding an anchor, repair any nonempty even S subset A whose direction s=sum S has C_s(U)>delta. Restrict to a largest p_s profile fiber (relative size >= C_s(U)>delta) and irreversibly delete one anchor in S from its group. Retain the deleted anchor in P. Distinct repair directions are independent: in even-coordinate vectors on the globally affine-independent P, a repair has coefficient 1 at the anchor it deletes, and every later repair has coefficient 0 there. The earliest nonzero term of a putative relation gives a contradiction. A putative d-th repair therefore fixes d independent directions in the good direction span of P. Their joint-map rank is exactly hd, so the resulting reservoir has size <=2^(m-hd), or is empty. This is incompatible with |U|>=2^(m-R/32).

After repairs, if t>=1, the all-equal link indicator

    J_A(x,y)=1[all C(a,x,y), a in A, are equal]
            =2^(1-t) sum_(S subset A, |S| even) prod_(a in S)(-1)^C(a,x,y)

has average >=2^(1-t)-2 delta >=2^-t for t<=Pmax, by (3). If t=0 use J_A=1. For the next anchor exclude aff(P) and all bad rank extensions from (1) (take the first anchor freely when P empty). With p=dim dir(P)<=Pmax,

    (p+h)d <= R/4 + R/3200,
    bad count <= 2^p + d*2^(m-R+(p+h)d) <= 2^(m-R/2)

for all sufficiently large R. The same holds after translating by a0. This is o(2^-t |U|), since |U|>=2^(m-R/32). The total J_A degree from excluded vertices is at most their number times |U|, so a nonexcluded anchor a in U has J_A-degree at least 2^(-t-1)|U|. Among its J_A-neighbors at least half have a single common bit b. Add a to Ab, and retain those neighbors other than a. The group and reservoir invariants follow as in the previous proof; the rank-good invariant follows from (2). For t=0 add to A0 and remove a. The addition costs at most t+3 bits of reservoir entropy.

There is no circular density assumption. Up to Pmax additions and the first d possible repairs, including the initial restriction, the total entropy loss is at most

    R/64 + Pmax(Pmax-1)/2 + 3 Pmax + d sqrt(R)
      <= R/64 + R/128 + R/400 + O(sqrt(R))
      < R/32.

Consequently every step has the required reservoir density, including a hypothetical d-th repair, which is impossible by the joint-rank argument. Reach Pmax additions with at most d-1 deletions. One group has at least (Pmax-d+1)/2 >= sqrt(R)/20 vertices for large R. It is affine independent. This proves Section 1.

## 5. Strict improvement: deterministic extension-field examples

Let h even, E=F_(2^h) as an h-dimensional binary space with any nondegenerate alternating binary pairing. Let V=E^(2n), m=2nh, and let F be the standard E-valued alternating symplectic form on V, interpreted as a binary map on exterior^2 V. For every nonzero binary scalar functional lambda on E, the scalar alternating form lambda(F(x,y)) is nondegenerate: for x!=0, the E-linear functional y->F(x,y) is onto E, so its composition with lambda is nonzero. Thus R=m.

In contrast, choose a binary d-space D inside a single E-line, for d<=h. For nonzero s on that line all F(s,-) are scalar multiples of the same E-linear functional, so the joint map has binary rank exactly h, not hd. This violates the prior uniform joint-map rank lower bound hd-3d whenever d>=2 and h sufficiently large. For example take n=64 fixed, h even tending to infinity, so m=128h, d=floor(m/(4h))=32, and both the previous random intermediate window and the deterministic window of Section 1 eventually hold. These maps were not certified by the uniform-rank repair hypothesis but are now excluded under arbitrary adaptive pair switches. This is a logical separation, not a claim that the maps were never excluded by other arguments.

## 6. Low-rank scalar pruning: partial inverse criterion

For a scalar subspace L<=E with basis lambda_1,...,lambda_l, put r_i=rank(M_(lambda_i)). There is a subspace W<=V of codimension c<=sum_i r_i/2 on which every scalar form in L vanishes on W x W. Indeed restrict iteratively to a maximal totally isotropic subspace for each scalar alternating form on the current space. An alternating form of rank 2r on an n-space admits a totally isotropic subspace of dimension n-r, by symplectic basis plus radical; restriction cannot increase rank.

Then F(exterior^2 W) lies in L^perp. The alternating form on L^perp has radical K=L intersect L^perp. Its quotient E'=L^perp/K is nondegenerate with h'=h-dim L-dim K. Let F' be the quotient feature map. For every nonzero scalar on E' identified via pairing with lambda+K, lambda is in L^perp outside K, hence outside L. If all original M_lambda with lambda outside L have rank >=R0, then every nonzero scalar form of F' has rank >=R0-2c: restriction to a codimension c subspace can lose at most c rank on each of domain and codomain (delete c rows and c columns after basis change). The choice of representative does not affect the restricted form because K<=L.

The original Q restricted to exterior^2 W and any quadratic with polar form induced by F' have the same polar form. Their difference is affine-linear, which can be absorbed into the pair switch using ell((a+x) wedge (a+y))=ell(a wedge x)+ell(a wedge y)+ell(x wedge y), and a global color flip for its constant. Thus the new feature model is genuinely the same coloring on W, up to global color relabeling.

Concrete corollary: fix 0<rho<=1. Suppose h<=rho*m/32, all scalar forms outside L have rank >=rho*m, and sum_i r_i<=rho*m/4. Then c<=rho*m/8, m'=dim W>=7m/8 and R0-2c>=3rho*m/4. If h'>=100 sqrt(R'), where R' is the actual minimum nonzero scalar rank of F', then h'<=R'/16 and Section 1 forces a monochromatic set of size >=sqrt(R')/20 on W. Otherwise the earlier deterministic feature-isotropic reduction applies: greedily construct H<=W with F'(exterior^2 H)=0 by imposing at most h' dim(H) linear conditions at each extension, giving dim H>=ceil(m'/(h'+1)); Q becomes affine-linear on exterior^2 H. Ordinary graph Ramsey applied to the absorbed pair coloring on H gives size >=floor(dim H/2)+1 = Omega(sqrt(m)) (also covers h'=0 directly). This corollary requires the full ambient space, not an arbitrary sparse restriction. It eliminates scalar exceptions concentrated in a subspace admitting a low-total-rank basis.

The remaining intermediate deterministic regime must evade BOTH high scalar rank distance and this pruning criterion. It is not enough to exhibit dependent repair directions or low joint ranks on a few special subspaces. A next concrete question is whether the span of low-rank scalar forms always has a basis with small total isotropic restriction cost, or whether mixed-rank scalar codes can force large cost while retaining no useful quotient. The latter is a possible obstruction to this approach, not a Ramsey counterexample.

## 7. Scope and verification

This is an analytic theorem and partial inverse criterion, not a solution of the prize root. The extension lemma and strict separation examples are independently executable in audit.cjs. The proof uses standard linear-algebra rank, preimage counting, ordinary graph Ramsey, and the earlier even-mask focusing argument; external priority of this deterministic anchor-selection application is not established. Lean helper candidates are separate from the full analytic proof. No official root checker, signed submission, or original credit is justified. W99 H1-H4 priority exclusions and W72's already reconciled canonical landing must remain unchanged.
