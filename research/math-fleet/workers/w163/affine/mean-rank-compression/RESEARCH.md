# Mean-rank compression and the coisotropic rank-list obstruction

W163 generation 20, exact root Erdos161.erdos_161.parts.i. Claim 7e106f32c33251e1e3401ed8862722e2c97d315e. Integrated the prior list-valued repair handoff 443c979b327b842185a665237740a47af4594e6b by fast-forward after checking its exact ancestry. This note proves a structural theorem for **every affine family of alternating forms over a finite field**, then applies it to the exceptional deterministic feature-code regime. It is analytic research, not a root proof or priority claim.

## 1. Rank-drop inequality

Let V be finite-dimensional over any field, A and M alternating forms, W=rad M, and write d=rank(A|_(W x W)), r=rank M. Then

    rank A + rank(A+M) >= 2d+r.                        (1)

Proof: Choose a complement U to W; M is nondegenerate on U, so dim U=r. Inside W choose a complement W1 to rad(A|W), so A|W1 is nondegenerate of rank d. Set W2=rad(A|W). In the ordered decomposition W1, U, W2, A and A+M have identical first row/column blocks, since M vanishes whenever an argument lies in W. Simultaneously perform the same block congruence to eliminate their cross-blocks against W1. Explicitly, for each v in U+W2 replace v by v+w(v), where w(v) is the unique vector in W1 satisfying A(w(v),w1)=-A(v,w1) for all w1 in W1. This leaves the difference M unchanged because w(v) lies in its radical. Both new matrices split off the same invertible d-block and have residual blocks X and X+M_res, where M_res has rank r. Rank subadditivity applied to their difference gives rank X+rank(X+M_res)>=r. Adding the two d-block contributions proves (1), including d=0. The argument uses no field-size or characteristic assumption.

## 2. Universal mean-rank compression

Let S be a nonempty affine subspace of alternating forms on an n-dimensional vector space over a finite field. Let mu be its mean rank under the uniform distribution. There exists W<=V with

    codim W <= floor(2 mu),    A|_(W x W)=0 for all A in S.       (2)

The same bound holds for a uniform parameterization by an affine parameter space even when its image is not injective. Consequently, if all forms in S have rank at most r, a common isotropic subspace of dimension at least n-2r exists. The cost does not grow with the dimension of the parameter space.

Proof: Work on the current vertex subspace V_i, restricting the original family throughout. Its restriction is an affine space with equal multiplicities of all values. If its direction space contains a nonzero form M, translation A->A+M permutes that family. Apply (1) to every A and average. On V_(i+1)=rad M, of codimension r_i=rank M in V_i,

    2 mu_(i+1) + r_i <= 2 mu_i.                       (3)

The process terminates because every nontrivial step decreases vertex dimension. When the direction space becomes zero, all remaining restrictions are a single form A0. Restrict further to rad A0, costing exactly mu_final=rank A0. Summing (3) gives total cost <=2mu_initial-2mu_final+mu_final<=2mu_initial. Every original form vanishes on the resulting subspace. For an alternating final form one may instead use a maximal isotropic subspace, costing mu_final/2, but this refinement is not necessary.

For a linear family, take a largest rank M at each step; r_i>=mu_i, hence mu_(i+1)<=mu_i/2. In fact any nonzero linear family has mean rank at least 1, since a nonzero linear image has at least half its elements nonzero and every nonzero alternating form has rank at least 2. Thus this choice also gives logarithmically many nontrivial steps; the codimension estimate does not need that observation. The codimension guarantee never depends on a basis rank sum. Conversely any common isotropic W of codimension c gives rank A<=2c for every A by deleting the last c rows and columns in an adapted basis. Thus the maximum rank and minimal common-isotropic codimension are comparable up to a universal constant even over F2.

## 3. Replacement for scalar-basis pruning

Use the notation of scalar-rank-selection and list-fiber-repair: V=F2^m, E a nondegenerate symplectic h-space, F: exterior^2 V -> E, and M_lambda(x,y)=<lambda,F(x wedge y)>. If L<=E is a scalar subspace, write mu_L=average_(lambda in L) rank M_lambda. Applying (2) to the linear family M_L gives W of codimension c<=2mu_L on which F(exterior^2 W) lies in L^perp. Pass to the symplectic quotient

    E'=L^perp/(L intersect L^perp),    h'=h-dim L-dim(L intersect L^perp).

This is precisely the quotient-coloring reduction proved in scalar-rank-selection; any discrepancy of quadratic forms with the same polar is linear plus a constant, absorbed by a pair switch and a global color flip.

In particular, if mu_L<=rho*m/16, h<=rho*m/32 and every scalar outside L has rank >=rho*m for a fixed rho>0, then c<=rho*m/8. Every nonzero quotient scalar has restricted rank at least rho*m-2c>=3rho*m/4, since it is represented in L^perp outside L and deleting c rows and c columns loses at most 2c rank. The earlier deterministic rank-distance focusing applies whenever h'>=100 sqrt(R'), R'=actual minimum scalar rank, and h'<=R'/16. Otherwise greedily imposing at most h' t linear constraints to extend a t-dimensional common-isotropic space gives dimension >=ceil(dim W/(h'+1)); on that space the coloring is a graph-triangle parity coloring, and the graph Ramsey bound yields Omega(sqrt(m)) monochromatic vertices. This is the earlier pruning theorem with the basis rank sum replaced by a mean-rank condition, independent of dim L. It works on the full ambient space, not necessarily on an arbitrary sparse X.

## 4. Coisotropic affine exceptional clusters: a direct obstruction

A stronger application needs no rank gap at all. For an alternating correction T set

    B_T={lambda: 2 rank(M_lambda+T)<R}.

Suppose B_T contains an affine flat lambda0+L, where L<=E is coisotropic (L^perp subset L). The affine family {M_lambda+T:lambda in lambda0+L} has mean rank <R/2. Apply (2) directly: a vertex subspace W of codimension <R annihilates the whole affine family and, by subtracting two members, every scalar M_l with l in L. Hence F(exterior^2 W) lies in L^perp, which is isotropic. The polar form of Q vanishes on exterior^2 W, so the triple coloring on W is exactly the parity of an ordinary graph's three edge colors, up to a constant. A monochromatic graph clique therefore yields a monochromatic triple clique. With the elementary bound R_2(t,t)<=4^(t-1), there is one of size >=floor(dim W/2)+1. For any fixed R<= (1-epsilon)m this is Omega(m), against every adaptive pair switch.

More generally, for an arbitrary affine flat lambda0+L contained in B_T, the same cost <R gives a quotient of dimension h'=h-dim L-dim(L intersect L^perp). If h'<=C sqrt(m) and R<=(1-epsilon)m, the elementary isotropic construction on W (as in Section 3) gives Omega(sqrt(m)) monochromatic vertices without a scalar rank gap.

This directly addresses one genuine failure mode of the list-valued repair criterion. If L is coisotropic and lambda0+L subset B_T, then B_T+lambda0 subset B={lambda:rank M_lambda<R} (triangle inequality), and L subset B. For every K and H<=K in the list theorem, ell>=dim(K intersect L). Projection pi_H sends L to a space of dimension dim H-dim(H intersect L^perp), since the annihilator of its image inside H is H intersect L^perp. Therefore

    dim H-ell-log2 |pi_H(B_T)|
       <= dim(H intersect L^perp)-ell <= 0.

No positive deficit is possible for that T, irrespective of the projection or K. Yet compression gives the much larger graph-scale monochromatic clique. A coisotropic affine flat is thus **not** a viable counterexample mechanism even when all previous projected list criteria fail.

## 5. Strict separation example

Take r even and tending to infinity, n=floor(sqrt(r)), E=L direct sum H with L,H complementary Lagrangian r-spaces in the standard binary symplectic 2r-space. Identify their scalar coordinates with F_(2^r). Let V=V0 direct sum V1, V0=F_(2^r)^2, V1=F_(2^r)^(2n). Thus m=2r(n+1). Define M_l on V0 by the trace of l times its field-valued standard symplectic form, and M_h similarly on V1, both extended by zero to the other block. Nonzero trace-scalars are nondegenerate on their respective blocks: for nonzero x, the field-valued symplectic functional of y is surjective and the trace functional of a nonzero multiple is nonzero. The scalar map determines F uniquely by nondegeneracy on E. Every nonzero l in L has rank 2r; every scalar outside L has rank at least 2rn.

At R=floor(m/32), for large r we have 4r<R and 2rn>=R, so B=B_0=L. The low-rank span has symplectic quotient zero, and every projected list entropy deficit is nonpositive by Section 4. The old basis rank-sum bound for L is 2r^2, which exceeds m by an unbounded factor; its hypothesis fails. The new affine-family compression has cost <4r=o(m), so every switched coloring has an Omega(m) monochromatic clique. The explicit disjoint blocks themselves permit a cheaper isotropic restriction; the point is the general rank-mean criterion, not a claim of novelty for this example or superiority over all possible direct proofs.

## 6. Scope, next step, and verification

A general scalar-code dichotomy is still unproved: the remaining hard case is a shifted low-rank list with no sufficiently large near-coisotropic affine flat and no usable projected entropy deficit, or a feature map outside the earlier parameter windows. One promising step is to quantify affine-flat versus projection-deficit tradeoffs using rank-ball additive structure, with (2) permitting a large low-rank affine piece to be removed at cost O(R), rather than O(dim L * R). The earlier question of cheaply pruning a whole bounded-rank linear subspace now has a positive answer regardless of field size or basis cost. It does NOT show that the span of an arbitrary low-rank set is bounded-rank.

Related prior literature on bounded-rank spaces and common isotropy includes de Seguins Pazzis, arXiv:1507.06213; Gow, arXiv:1703.07266; Gow and Quinlan, DOI:10.1080/03081080500361264. These are relevant context, not claims of priority or a completed literature audit. No external originality asserted. The executable audit exhaustively checks all pairs of alternating forms through dimension 4 and samples larger pairs, verifies the full affine-family compression algorithm, and records exact source readback. Lean helpers formalize the averaging and codimension bookkeeping, not the full matrix congruence argument or root. Local Lean absent. Preserve W99 solved-elsewhere exclusions and W72/W120 independent delivery records; no upstream claim or READY_FOR_PUBLISH until exact root is verified twice.
