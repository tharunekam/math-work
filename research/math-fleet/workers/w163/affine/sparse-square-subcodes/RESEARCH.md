# Sparse square orbits, common-image subcodes, and the nilpotent alternative

W163, exact target Erdos161.erdos_161.parts.i. Generation 29 acquired after expiry of generation 28, guarded registry commit b19b85f712f938556c88c60e147cf1a673616a21. Base worker head 72525389dd8f1799125ee0d99c8a4b41d48db9a5 (trace/Frobenius selector audit). This research continues the joint orbit handoff 0e4bb55a3fdc993bb36b274d118e197d17e39b44 and tilted single-direction work 745ade84affec029f810a3d2f701df8668b9871e. The affine mean-rank compression lemma is prior W163 work (098011f632dff5dc879d2a8e5c91486d096f3a23); rectangular rank-drop compression also appears in the latest trace-selector audit. The new step is a sparse window for an entire direction subcode, followed by balanced compression of evaluation maps and a nilpotent image bound. No original upstream claim.

## 1. Statement

Let (V,M) be a nondegenerate alternating F2 space of dimension n. Let A_x=P+E_x be an affine operator family indexed uniformly by a finite binary parameter space H, where E is linear and M(A_x u,w) is alternating for every x. Write F_x=A_x^2+A_x and mu=mean_x rank F_x. A common isotropic space means one totally isotropic for M and all M(A_x -, -).

For any s-dimensional direction subspace H_s<=H, choose a basis h_1,...,h_s and set E_i=E_(h_i). Define C_s=(4s+24 binom(s,2))*mu.

There exists W<=V with codim W<=C_s on which, for EVERY v in W,

* span{E_i^2 v:1<=i<=s} is common isotropic;
* for every h=sum_i epsilon_i h_i, E_h^2 v=sum_i epsilon_i E_i^2 v.

In contrast with the previous full monomial box, no factor exponential in s appears.

Suppose no common d-dimensional isotropic space exists, d>=1. Then there are H_0<=H_s and J<=V with

    codim_(H_s) H_0 = dim J = q <= 2(d-1),
    E_h^2(W) subset J   for ALL h in H_0,
    rank(E_h|W) <= q+d-1+4mu   for ALL h in H_0.

Consequently there exists Z<=W with codim_W Z<=2(q+d-1+4mu) on which all forms M(E_h -, -), h in H_0, vanish identically. This is a hybrid compression: removes at least s-2(d-1) scalar directions with vertex loss at most C_s+6(d-1)+8mu, using no centrality, idempotence, trace selector, rank balance, or low-rank spectral hypothesis. In particular

    rank E_h <= C_s+3(d-1)+4mu   for all h in H_0.     (1)

This is a uniform subcode conclusion, not merely the existence of one small-rank polynomial. The stronger restricted-rank statement avoids paying C_s again when the subcode is eliminated on W.

## 2. Derivative budgets (prior identities)

All A_x and E_h are self-adjoint for M and associated alternating forms. Put R_i(x)=F_x+F_(x+h_i). Expansion gives

    [A_x,E_i]=E_i^2+E_i+R_i(x),
    [E_i,E_j]=F_x+F_(x+h_i)+F_(x+h_j)+F_(x+h_i+h_j),

where brackets are the sum of products. Thus mean rank R_i<=2mu, rank [E_i,E_j]<=4mu. R_i is affine in x, and M(R_i(x)-,-) is alternating. The prior mean-rank lemma gives U_i<=V of codim <=4mu such that M(R_i(x)u,w)=0 for all u,w in U_i and all x.

For reference the mean-rank lemma uses a nonzero alternating direction D of rank r, restricts to its radical, and obtains rank B+rank(B+D)>=2 rank(B|rad D)+r by eliminating a common nonsingular principal block of B|rad D. Averaging over the parameter translation decreases mean rank by at least r/2 at cost r. The constant terminal form can be killed at cost its rank (or half its rank). Total codim<=2 times original mean rank.

## 3. Sparse two-direction transfer

Impose E_i v in U_i for each i. For each i<j set C=[E_i,E_j], and additionally impose

    Cv=C E_i v=C E_j v=0,
    E_j^2 v in U_i,
    E_i v in U_j,
    E_i E_j v in U_j.

All are linear constraints. The first group costs <=4mu*s; each pair costs <=3(4mu)+3(4mu)=24mu. Their intersection is W. These constraints allow precisely the local commutations needed below, not global commutation.

Write E=E_i, G=E_j, A=A_x, and b(u,w)=M(Au,w). On W, GEv=EGv, GE^2v=E^2Gv, and EG^2v=GEGv. Self-adjointness gives

    M(E^2v,G^2v)=M(GE^2v,Gv)=M(EGv,EGv)=0,
    M(E^3v,G^2v)=M(E^2v,EG^2v)
                =M(GE^2v,EGv)=M(E(EGv),EGv)=0.

The latter uses alternation of M E. Also M(G^2 E v,EGv)=M(G(GEv),GEv)=0, and M(GEv,EGv)=0. Thus all the deterministic derivative terms in the following two transfers vanish:

    b(E^2v,G^2v)+b(Ev,EG^2v)
       = M([A,E]Ev,G^2v)=0;
    b(Ev,GEGv)+b(GEv,EGv)
       = M([A,G]Ev,EGv)=0.

The respective R_i and R_j terms vanish by the U_i/U_j constraints. Since EG^2v=GEGv and GEv=EGv, the first pairing equals b(EGv,EGv)=0 by alternation of b. Diagonal pairs and the reverse orientation are zero by alternation and symmetry. This proves common isotropy of the entire square orbit. Since C v=0 for every pair, expansion of (sum epsilon_i E_i)^2 on v proves exact linearity of the square evaluation on W.

## 4. Balanced compression of evaluation maps

We use the following elementary rectangular version of the rank-drop proof (the underlying rectangular inequality was already used in the trace-selector audit). For a linear family L_v:X->Y indexed uniformly by a binary vector space W, of mean rank beta, there exist X_0<=X and J<=Y with codim X_0=dim J=q<=2beta and L_v(X_0) subset J for every v.

Proof: start with all columns X and all rows Y*. If the restricted linear family is nonzero, choose a nonzero direction D of rank r. Restrict the current columns to its right kernel and current rows to its left kernel, both of codimension r. For any restricted matrix B let t be the rank of its bottom-right block on these kernels. In bases adapted to the two kernels, D has a rank-r top-left block and all other entries zero. Split off a common nonsingular t by t pivot block of B in the bottom-right corner by row/column elimination. The same operations apply to B+D, because D vanishes on its pivot rows and columns. The remaining difference still has rank r. Rank subadditivity yields

    rank B+rank(B+D)>=2t+r.

Averaging over the direction translation drops the mean by at least r/2. The cumulative loss on EACH side is q=sum r<=2beta. At termination the linear family is zero (its value at zero is zero). The final column subspace is X_0; the annihilator of the final row subspace is J. No assumption that the matrices are symmetric or that the family has a large field is used.

Apply this with X=H_s, Y=V, L_v(h)=E_h^2 v for v in W. Section 3 ensures that L_v is linear in h as well as v. Its image is common isotropic, so rank L_v<=d-1. Balanced compression gives H_0,J,q as claimed. In particular rank(E_h^2|W)<=q and rank E_h^2<=codim W+q for h in H_0. This is a common image statement on the SAME W, stronger than separate low-rank polynomial relations. No union bound over scalar combinations is necessary.

## 5. Nilpotent image lemma on an arbitrary vertex domain

For any direction h and any linear domain D<=V, put E=E_h and K=D intersect ker E^2. Then there is a common isotropic subspace of dimension at least

    rank(E|D)-rank(E^2|D)-4mu.                         (2)

Indeed E(K) has dimension rank(E|D)-rank(E^2|D), by rank-nullity applied to E and E^2 on D (equivalently ker(E|D) subset ker(E^2|D)). E(K) is M-isotropic because E is self-adjoint and E^2 vanishes on K. With R_x=F_x+F_(x+h), the derivative identity gives

    E A_x E = E^2 A_x+E^3+E^2+E R_x.

For u,w in K, the first three terms pair to zero with w under M by self-adjointness of E^2 (and E^3). Consequently the alternating form on K given by M(A_x E u,E w) equals M(E R_x u,w); its rank is at most rank R_x. This is an affine family in x of mean rank <=2mu. Apply the earlier alternating mean-rank lemma on K to obtain L<=K of codimension at most 4mu where all those forms vanish. Then E(L) is common isotropic and has the asserted dimension. Importantly D need not be symplectic or invariant under E or A_x.

Under absence of a common d-space, (2) implies rank(E_h|D)<=rank(E_h^2|D)+d-1+4mu. Apply this to D=W and h in H_0. Section 4 yields rank(E_h|W)<=q+d-1+4mu, proving (1) by adding codim W. For the hybrid conclusion, apply the mean-rank lemma on W to the LINEAR family of alternating forms M(E_h -, -)|W, h in H_0. Their mean rank is at most q+d-1+4mu, giving Z at cost <=2(q+d-1+4mu). On Z the original affine family loses at least dim H_0 scalar directions. If H_s=H, its surviving linear dimension is at most q. This deduction does not replace A_x by a rounded family or increase mu.

## 6. High-rank direction code and rank-ball consequences

Take s=2d-1. If H contains an s-dimensional direction subspace all of whose nonzero h have rank E_h>tau, where

    tau=(4s+24 binom(s,2)+4)*mu+3(d-1),

then a common d-dimensional isotropic space exists: otherwise H_0 has dimension >=s-2(d-1)=1, contradicting (1).

In particular for fixed mu<=mu0, fixed eta>0, a direction code of dimension at least 2d-1 and minimum nonzero direction rank >=eta*n forces graph-scale common isotropy d=Omega(sqrt(n)): choose d=floor(epsilon sqrt(n)) with epsilon^2<eta/(96(mu0+1)); for large n, tau<=48mu0*d^2+3d<eta*n. This avoids the rank-balance and approximate idempotence assumptions of the selector-purification route.

Alternatively, if no common d-space exists, the low-rank direction ball B_tau={h:rank E_h<=tau} has relative density at least 2^(-(2d-2)) in H. Choose a maximal linear U with U intersect B_tau={0}; dim U<=2d-2 by the code criterion (also if dim H<2d-1). Every coset h+U intersects B_tau, since otherwise span(U,h) contradicts maximality. Hence |B_tau|>=2^(dim H-dim U). The density claim includes 0 in B_tau and uses no additive-combinatorics theorem. It does not give the O(n^(1/4)) conditional deficiency previously sufficient for full feature compression at d~sqrt(n). Closing that remaining intermediate range or extracting a suitable high-minimum-rank code in the actual conditional rank-list regime is still required.

## 7. Exact square-zero separation

Let K=F_(2^m), let P=diag(1,0) on K^2, and E_h=[[0,h],[0,0]] for h in any binary subspace of K. Then E_h^2=0 and [P,E_h]=E_h, so all P+E_h are idempotent. Double the binary space W0=K^2 to V=W0+W0* with hyperbolic M, representing each A by diag(A,A^transpose). These are self-adjoint with alternating associated forms, mu=0, and every nonzero direction has binary rank 2m=n/2. Nevertheless every direction square vanishes. The previous pure squared-direction spectral-complexity criterion is powerless in this regime. The nilpotent image lemma gives dimension 2m exactly; the new high-rank code theorem sees this case without imposing an impossible spectral lower bound. This is an example distinguishing the alternatives, not a claimed Ramsey construction or a new external priority result.

## 8. Verification and scope

Exact Python 3.13.5 audit: two successful deterministic executions, byte-identical stdout. Commands: python3 audit.py > audit.stdout; python3 audit.py > replay.stdout; cmp audit.stdout replay.stdout. Audit source Git blob 08463515a002e220d1c420624dabd3d6f403f0a7, SHA-256 970c39556b2c9d554856fd04334f7dc4383838775595d58b167b500e34d8e130; stdout Git blob d160fc0229c78619630c4cee8a564f71fed8e4e3, SHA-256 f3ba7eab470dd49c61ae391b275b815b8a88f6cf09447863e3459ee38cdeffb8. Checks cover 265 families (173 positive mean, 93 noncommuting), 908261 square pair checks, 11018 square-linearity checks, 302476 rectangular rank pairs, 135741 evaluation profiles, 2281 common-image checks, 29562 nilpotent rank checks, 2598 constructed nilpotent spaces (977 restricted), 265 hybrid checks and seven constructive high-rank code examples (five orbit and two nilpotent branches). Quadratic pair identities on large W are checked on a basis and pair sums, which determine each quadratic function; evaluation maxima are enumerated on small domains, not claimed exhaustive on large ones. Exact finite diagnostics do not substitute for analytic or kernel proof.

SparseSquareSubcodes.lean formalizes local transfer, square expansion, the exact nilpotent sandwich restriction and elementary rank-budget arithmetic; full linear-algebra compression argument remains analytic. Local Lean/lake and DNS unavailable; pinned hosted helper run requested. Original independent hosted run 47511497103 job 145647556588 independently reconfirmed completed success; prior 48299151500, 48291536462, 48279965474 and 48268683388 queued at inspection. No official root checker, no READY_FOR_PUBLISH. Public root still open on 2026-12-09 UTC (https://lefttosolve.com/p/Erdos161.erdos_161.parts.i). Brave required originating browser context. Related prior art: Elek--Grabowski, DOI 10.4171/GGD/623, rank-metric almost-commuting matrices, not invoked; elementary rank-drop argument from earlier worker. External originality unconfirmed.

W99 H1--H4 excluded: solved-elsewhere notes 1426878,1427141,1427223,1427281, H1 prior signed 36645; no credit or delivery for those. W72 existing landings preserved, fresh signed receipt and solved-elsewhere API retrieval unavailable, no duplicate. W120 untouched. Root remains open. Next step: exploit low-rank direction subcodes and the same-window restricted-rank compression in the conditional rank-list setting, or extract high-rank codes of size O(sqrt(n)) by the rank-profile entropy route.
