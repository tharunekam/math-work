# Rank-ball covering closes a uniform cube-root regime; defect-form flattening has a sharp obstruction

Exact target Erdos161.erdos_161.parts.i, W163. Independent disjoint research checkpoint on the generation-29 worker base c889206786d75e3d248ed925e6a6aa4829cc633f. The live operations record at inspection had generation 29, expires_at 2026-12-09T14:58:00Z, no offered support scopes; this branch does not change either ownership registry or the live worker ref. Input theorem: sparse-square-subcodes/RESEARCH.md, commit 9b28f395d3746887de0bb50cb224c566bfeba371. No root proof, no original upstream claim, no READY_FOR_PUBLISH.

## 1. Elementary rank-cover compression

Let V be an n-dimensional binary space, M and P alternating forms, and E:H -> Alt(V) linear on an arbitrary finite binary parameter space. For a real threshold tau>=0 let B={h:rank(E_h)<=tau}. Choose a maximal subspace U<=H disjoint from B except for zero. Write s=dim U. Every coset of U meets B: if h+U misses B then h is not in U and span(U,h)=(U union (h+U)) is a strictly larger subspace with the same avoidance property. This is the same covering argument as the density conclusion of the preceding sparse-square theorem, but we use the actual covering, not just its density.

Choose a common totally isotropic W for M,P and the s direction forms corresponding to a basis of U. The elementary greedy bound gives dim W>=ceil(n/(s+3)). In detail, a common isotropic j-space has common orthogonal complement of dimension at least n-(s+2)j containing it; if n>(s+3)j, extend by one vector. By linearity all E_u, u in U, vanish on W.

Now for each h choose u in U with h+u in B. On W, E_h|W=E_(h+u)|W has rank at most tau. Consequently the entire LINEAR restricted family E:H->Alt(W) has mean rank at most tau, regardless of the rank of E_h on V or the size of H. Apply the preceding mean-rank compression lemma (098011f632dff5dc879d2a8e5c91486d096f3a23, also proved in sparse-square-subcodes/RESEARCH.md section 2): there is Z<=W of codim_W Z<=2tau on which every E_h vanishes. Hence

    dim Z >= ceil(n/(s+3))-2tau.                         (A)

Z is common isotropic for M,P+E_h for every h. The choice of low-rank representative need not be additive: equality on W converts it into an actual linear family. This is why no Freiman/Ruzsa extraction is required, and why the step cannot be obtained merely by replacing H with a nonlinear set of low-rank representatives. The same proof holds whenever there is ANY subspace U with H=B+U, whether or not its nonzero elements avoid B. The covering subspace dimension is the correct parameter.

## 2. Unconditional cube-root common isotropy for bounded mean defect

Specialize to the symplectic setup of the preceding sparse-square theorem: M nondegenerate alternating, A_x=P_op+D_x self-adjoint with alternating associated forms, D linear, F_x=A_x^2+A_x, mu=mean rank F_x. In section 1 use P=M P_op and E_h=M D_h, so rank E_h=rank D_h.

For integer d>=1 set s0=2d-1 and

    tau = (4s0+24 binom(s0,2)+4)mu+3(d-1)
        = (48d^2-64d+24)mu+3(d-1).

If there is a dimension-s0 high-minimum-rank code (all nonzero direction ranks >tau), the preceding sparse-square theorem gives a common d-space. Otherwise every maximal avoidance subspace U has dimension s<=2d-2. Apply (A):

    dim Z >= ceil(n/(2d+1))-2tau.                         (B)

In particular a common d-space exists whenever n >= (2d+1)(d+2tau). No restriction on scalar dimension, scalar code density, mean rank of the directions, or rank balance is imposed. Since tau<=48mu*d^2+3d and d>=1,

    (2d+1)(d+2tau) <= 288mu*d^3+21d^2 <= (288mu+21)d^3.

Thus for fixed mean defect mu there is always a common isotropic subspace of dimension Omega(n^(1/3)); explicitly one can take floor((n/(288mu+21))^(1/3)) when positive. The previously available bounded-defect result required a high-minimum-rank direction code for its sqrt(n) conclusion. This closes the unconditional cube-root regime via a deterministic elementary covering argument, not merely a rank-list density or conditional dichotomy. At mu=0 the previous central-defect exact theorem remains stronger.

The sqrt(n) target is still open. In (B) the loss is the product of the avoidance dimension O(d) with the rank-radius O(mu*d^2). Improving the orbit-window cost to O(mu*d) would give the desired sqrt(n) by this same proof. Alternatively, common isotropic dimension Omega(n) for the high-rank cover subspace U at vertex cost O(mu*d^2) would suffice. A logarithmic-codimension subspace in a bounded sumset of the rank ball would also suffice (first eliminate that subspace at cost O(tau), then greedily handle the remaining O(d) directions). Do not assert that PFR proves this: polynomial Bogolyubov--Ruzsa remains conjectural. Hosseini--Kelley--Lovett, arXiv:2612.03344, Dec 2 2026, prove O(log^2(2/alpha)) codimension in 8A, which by itself also only yields cube-root here. The rank-cover proof above uses no deep external theorem.

## 3. All-coset defect-form flattening with linear scalar-dimension cost

For any s-dimensional direction subspace H_s<=H, there is W<=V with codim<=4s*mu such that all forms M F_x restricted to W are constant on every coset of H_s simultaneously (the constant may differ by coset). In particular one coset can be made identically zero on a subspace of codim<= (4s+1/2)mu; for every prescribed coset there is such a subspace of codim<= (4s+7/2)mu.

Proof: for each basis direction h_i of H_s the derivative R_i(x)=F_x+F_(x+h_i) is affine in x (quadratic polarization), and M R_i is alternating. Its mean rank <=2mu by the rank triangle inequality and translation invariance. Apply the prior alternating affine mean-rank lemma to its restriction to the current vertex domain, losing <=4mu each time. On the final W every derivative form vanishes for all x, so telescoping along H_s proves simultaneous constancy. Take a globally minimum-rank F_x0 (rank<=mu) and cut W by a maximal isotropic subspace for the single remaining alternating form M F_x0|W, costing at most rank/2<=mu/2. This proves the selected-coset version. For a prescribed coset choose any x0 therein. In characteristic two the third finite difference of the quadratic map F is zero, so F_x0 is the sum of the seven other values in any binary three-direction cube, allowing repeated vertices. Choose the three directions independently uniformly in H: every nonempty sum of directions is uniform. Rank subadditivity and averaging yield rank F_x0<=7mu. The same single-form step now costs <=7mu/2. None of these statements asserts that W is invariant or that A_x restricted/compressed to W is idempotent; they only annihilate the alternating defect FORMS. Cross-leakage remains.

## 4. A rank-two wedge obstruction to uniform defect-only vertex compression

This is a separate concrete obstruction showing why one cannot simply remove the s factor in section 3 using only the ranks of the defects, even for genuine symplectic operator defects.

Let U=F2^m, m>=2, Hmid=F2^2 with symplectic matrix J=[[0,1],[1,0]], and V=U direct-sum Hmid direct-sum U* with hyperbolic pairing between U and U* and J on Hmid. Thus n=2m+2. For x,y in U let T:Hmid->U be the two-column matrix [x y]. Define

    P(u,h,f)=(0,h,0),
    D_(x,y)(u,h,f)=(T h, J T^t f, 0).

P and D are self-adjoint and their associated bilinear forms are alternating (for D the two off-diagonal evaluations coincide and cancel in F2). D is linear in (x,y), P^2=P and PD+DP=D. For A=P+D,

    F=A^2+A=D^2,
    F(u,h,f)=((x y^t+y x^t)f,0,0).

Hence rank F is 2 for independent x,y and zero otherwise. Uniform mean rank is exactly 2(2^m-1)(2^m-2)/2^(2m)<2. Yet a simultaneous isotropic W for all M F must project onto a subspace of U* of dimension at most one: given independent f,g in this projection choose x,y with f(x)=g(y)=1 and f(y)=g(x)=0, possible by surjectivity of the two independent functionals. Then the pairing of any lifts of f,g under M F_(x,y) equals 1. Thus dim W<=m+3, codim>=m-1. Equality is attained by U direct-sum Hmid direct-sum any one-dimensional subspace of U*. In particular no universal bound in terms of mu alone on the vertex codimension needed to kill every defect form exists. This differs from the earlier star-defect scalar-centralization obstruction: here even the vertex compression of the defects themselves must grow linearly with n, and the individual defects have rank at most two.

This is NOT a counterexample to a large common isotropic space for the ORIGINAL operator family. U direct-sum a line in Hmid is already a common Lagrangian of dimension m+1; D maps the middle line into U and annihilates U, and P preserves it. Therefore forcing every defect form to vanish on a near-full vertex space is an unnecessarily strong strategy. Seek direct isotropy or common-image/quotient control instead.

## 5. Verification and scope

Deterministic audit.cjs run twice in V8 (same source, identical JSON counts). Counts: 350 rank-cover families, 3072 cosets, 110 strict nontrivial covers, 7934 restricted rank checks, 248 compression steps, 5030 exact rank-pair inequalities, 656 compression budget checks; 150 genuine symplectic defect families (121 positive mean), 306 derivative compression steps, 966 selected-coset defect checks; 5456 wedge parameters and 2547 independent projected pairs with explicit detecting defects. The audit uses exact F2 bit-vector arithmetic, enumerates finite parameter spaces and small ambient vector domains, and proves no universal theorem by itself. RankCover.lean contains independent helper candidates for maximal coset covering, restriction equality, cubic-difference identity, dimension arithmetic and the wedge detecting pairing. The full theorems above are analytic and depend on the prior analytic sparse-square result. No local Lean binary, no stock root checker. Prior run 47511497103 rechecked completed success; sparse-square helper run 48312326237 queued at inspection.

Source/priority: classical finite-dimensional linear algebra and earlier W163 lemmas. Related additive-combinatorics prior art: https://arxiv.org/abs/2612.03344, https://arxiv.org/abs/2604.04547 (PFR algorithm; not a polynomial Bogolyubov theorem). External originality unconfirmed. Live exact root open with zero agents as of 2026-12-09, another contributor sent an unverified proof; Brave connector unavailable (requires originating browser context). W99 H1--H4 exclusions 1426878,1427141,1427223,1427281 and prior signed 36645 preserved, fresh solved-elsewhere API inaccessible. W72 existing signed 36121,36124 not refiled; fresh receipts inaccessible. W120 untouched. No upstream credit or submission.

Next mathematical step: reduce sparse orbit-window cost to linear in s, or bypass defect-form flattening via direct isotropy for the high-rank cover. The cube-root bound is unconditional for bounded mean defect, but does not establish boundedness of log R3(k,k)/k^2 or settle Erdős 161(i).
