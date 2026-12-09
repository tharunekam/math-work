# Tilted cyclic-orbit isotropy and an approximate algebraicity dichotomy

W163, exact target Erdos161.erdos_161.parts.i. Independent research review based on the previous review checkpoint 4d613ceb76200a92897931fc1cdbe8cdbae67c62 (owner checkpoint c1fbf4aeaee308b5439124c287cd9438915d4704). The current generation 28 is assigned to w163-erdos161-triple-constraints until 2026-12-09T12:36:25Z; no offered support record matched this target at inspection. No registry or live worker edits. This is a complementary single-direction argument, not an attempt to assume or extract approximately idempotent selectors.

## 1. Statement

Let (V,M) be a nondegenerate alternating space over F_2 of dimension n. Let A_x=P+E_x be an affine operator family indexed uniformly by a finite binary parameter space H, with E linear and M A_x alternating for every x. In particular every A_x and E_h is self-adjoint for M and M E_h is alternating. Let F_x=A_x^2+A_x and let mu=mean_x rank F_x.

For any direction h and integer d>=1, write E=E_h and T=E^2. There is a linear subspace W=W(h,d) with

    codim W <= 4 mu (2d-1)

such that for EVERY v in W, the cyclic span

    L_v = span(v,Tv,...,T^(d-1)v)

is simultaneously totally isotropic for M and all M A_x. No assumption about rank(E^2+E), rank balance, minimal polynomial, or exact commutation is made. In particular, either there is such a common isotropic space of dimension d, or for EVERY direction h there is a nonzero polynomial p in F_2[t] of degree <d with

    rank p(E_h^2) <= min(n, floor(4 mu (2d-1))+d-1).             (1)

This alternative applies to large-defect tilted directions, which the previous idempotent-selector theorem could not handle. The actual bound in (1) is codim W+d-1, potentially much smaller.

## 2. The derivative error is affine and cheap

Write R_x=F_x+F_(x+h). Direct expansion in characteristic two gives

    R_x = E A_x + A_x E + E^2 + E.

Thus x -> R_x is affine and mean rank R_x <=2 mu by translation invariance and rank subadditivity. The form M R_x is alternating: M times a self-adjoint square is alternating because M(Ev,Ev)=0, M E is alternating by hypothesis, and the two commutator terms have the same diagonal and cancel. Equivalently M F_x and M F_(x+h) are alternating. This is a substantially different budget from rank(E^2+E), which can equal n even when mu=0.

Use the earlier W163 alternating mean-rank compression lemma (098011f632dff5dc879d2a8e5c91486d096f3a23): an affine family of alternating forms of mean rank beta has a simultaneous isotropic subspace of codimension <=2 beta. For completeness: restrict to the radical of any nonzero direction D of rank r. If the restriction of B to that radical has rank b, split off the same nonsingular b-dimensional principal block for B and B+D by congruence elimination. D is zero on the pivot rows and columns, so the remaining difference still has rank r. The rank triangle inequality on the residuals gives rank B+rank(B+D)>=2b+r. Averaging over the parameter translation drops mean rank by at least r/2 at codimension cost r. Iterate until the family is constant; kill that last alternating form at cost half its rank. The process terminates and the total codimension is <=2 beta.

Apply this to M R_x to obtain U with codim U<=4 mu and M(R_x u,w)=0 for all u,w in U, all x. This only annihilates the bilinear restrictions, not the entire images, and does not require U to be invariant under E.

## 3. Orbit-window transfer

For a self-adjoint E with M E alternating, any powers of the same vector pair to zero:

    M(E^a v,E^b v)=0 for all a,b>=0.

Indeed move powers to the center by self-adjointness. When a+b is even the value is M(E^j v,E^j v)=0; when odd it is M(E^j v,E^(j+1)v)=0 by alternation of M E.

Now define

    W = intersection_(0<=a<=2d-2) E^(-a)(U),

where E^(-a)(U) means the inverse image under E^a, not an inverse operator. Each inverse image has codimension <=codim U, so the window costs <=(2d-1)codim U<=4 mu (2d-1). For v in W, let b_x(a,b)=M(A_x E^a v,E^b v). If 0<=a<b<=2d-2, then

    b_x(a,b)+b_x(a+1,b-1)
      = M((E A_x+A_x E) E^a v,E^(b-1)v)
      = M((E^2+E) E^a v,E^(b-1)v)
        + M(R_x E^a v,E^(b-1)v)
      = 0.

The first term vanishes by the all-powers identity, the second because both orbit vectors lie in U. The transfer is exact; no iterative enlargement of mu or operator rounding occurs. When a=2i,b=2j with 0<=i<=j<d, iterating the transfer reaches a=b=i+j. The value is then zero because M A_x is alternating. Reversing the pair uses symmetry of M A_x. This proves L_v isotropic for every form, including M. Taking its dimension is the only remaining issue.

## 4. Rank-polynomial counting alternative

The d vectors v,Tv,...,T^(d-1)v are dependent precisely if p(T)v=0 for some nonzero p of degree <d. Put c=codim W. For each such p, the fraction of W in ker p(T) is at most 2^(c-rank p(T)) (if this exceeds one it is just a weak bound). If every nonzero p of degree <d has rank p(T)>=c+d, the sum of these fractions is <=(2^d-1)/2^d<1. A vector outside all the kernels therefore exists. Contraposition gives (1) for each direction if no common isotropic d-space exists.

A useful explicit consequence: if mu=O(1), some direction whose squared operator has every nonzero polynomial of degree <d at rank >=(8 mu+1)d suffices for a common isotropic d-space. At d on the order of sqrt(n), this covers high spectral-complexity tilted directions at a graph-scale clique dimension. Conversely any low-mu counterexample to such a clique must have an approximate polynomial annihilator for EVERY direction square. The statement alone does not establish the existence of a high-complexity direction or force the annihilators to be coherent across directions.

## 4a. Exactification of a low-rank polynomial annihilator on a symplectic quotient

Since T=E^2,

    [A_x,T]=R_x E+E R_x,

so its mean rank is <=4 mu. There is a LINEAR degree bound for every polynomial p of degree l:

    rank[A_x,p(T)] <= l rank[A_x,T].                            (2)

Proof by Horner induction: write p(t)=q(t)t+c. The scalar c commutes, and the commutator is [A_x,q(T)]T+q(T)[A_x,T]. Each of the two product ranks is bounded by the corresponding commutator rank. This is stronger than summing individual monomial bounds, which would cost quadratic degree. Mean rank in (2) is <=4 mu*l.

For K=ker p(T), put r=rank p(T) and D=K intersect K^perp, of dimension delta<=r. The quotient leakage ell_x=rank(K -> V/K induced by A_x) is <=rank[A_x,p(T)] because p(T) identifies V/K with its image and p(T) A_x v=[p(T),A_x]v on K. E preserves K, K^perp and D by self-adjointness. Choose a complement Z to D in K; the restricted symplectic form on Z is nondegenerate, with codim Z=r+delta<=2r. Let pi be its orthogonal projection. E'=pi E|Z is exactly the induced E on K/D under the isomorphism Z -> K/D, so p((E')^2)=0. Thus one approximate polynomial identity is made exact at loss <=2r, without needing E to preserve the chosen complement Z.

Moreover for the compressed affine family A'_x=pi A_x|Z, the new mean defect satisfies the refined bound

    mu' <= mu + min(r+delta, delta+4 mu*l).                      (3)

Indeed (A'_x)^2+A'_x = pi F_x|Z + pi A_x (I-pi) A_x|Z. The latter product has rank at most rank((I-pi) A_x|Z), which is <= min(r+delta,delta+ell_x): its image in Z^perp maps to V/K with rank <=ell_x, and the kernel of that quotient map on Z^perp is D. Averaging and (2) prove (3). In particular if K is nondegenerate, exactification incurs at most a factor (1+4l) in mean defect irrespective of r. If D is large, the extra term delta remains; one cannot silently claim bounded defect after repeated polynomial compressions. The next target is joint approximate algebraicity or polynomial-primary decomposition with low total loss, not another scalar-idempotence assumption.

## 5. Exact tilted example, showing that this is a distinct regime

For m>=2, take an element lambda of degree m in F_(2^m), and on its two-dimensional vector space over that field put

    E = [[lambda,1],[0,lambda]],
    P = [[0,0],[lambda^2+lambda,1]].

Then P^2=P, [P,E]=E^2+E and (P+E)^2=P+E. E^2+E is invertible. Regard these as binary operators on W0=F_(2^m)^2 and double to V=W0+W0* via A -> diag(A,A^transpose), with standard hyperbolic pairing. All doubled operators are self-adjoint and their associated forms alternating; mu=0, rank(E^2+E)=n=4m. But T=E^2 is multiplication by lambda^2 on both components (dual action on W0*), of minimal polynomial degree m; every nonzero p of degree <m gives an invertible p(T). With d=m the cyclic theorem applies despite maximal direction defect. This example is a separation from the earlier hypothesis, not a Ramsey counterexample.

## 6. Exact executable evidence and Lean status

Audit source and stdout are at 9b5be6f3458df5986799c89d87f9c588cac13486; blob hashes 1294027a20191531f0cf7b6cea25af8d13651506 and dc64645669069842288cf954a675bda03c1ff1e2. Original deterministic V8 execution and independently fetched immutable-source replay matched: 216 affine families, 604 directions, 3,572 derivative checks, 3,968 radical rank-drop checks, 604 common compressions, 1,987 windows, 16,665 sampled or searched vectors, 350,570 orbit-pair checks, 10,525 polynomial rank checks, 423 strict spectral cases including 395 with positive mean defect, and six exact maximal-defect tilted examples. The expanded audit additionally checks the linear Horner commutator bound, invariant-kernel leakage, exact quotient annihilation and refined compressed defect. Expanded deterministic stdout: {"families":216,"directions":604,"derivative":3572,"rankDrop":3968,"compression":604,"orbitWindows":1987,"orbitVectors":16665,"orbitPairChecks":350570,"polynomials":10525,"strictSpectral":423,"positiveMeanSpectral":395,"tiltedExamples":6,"polynomialCommutators":58946,"kernelLeakage":58946,"quotientChecks":2642,"compressedDefects":16208}. These are finite diagnostics, not a substitute for the analytic proof or a Lean kernel proof.

The Lean candidate covers derivative and commutator identities, shift-to-center identities and the orbit-pair theorem with explicit bilinear assumptions. It does not formalize the entire finite-dimensional codimension and rank-polynomial argument. No local Lean/lake is available. Hosted checker pinned to prior W163 helper environment, not the stock root checker. Original hosted run 47511497103 reconfirmed successful; preceding 48279965474 still queued at inspection. Public root open on 2026-12-09 UTC; no accepted proof shown despite another contributor's earlier filing. Brave requires originating browser context. Related literature on rank-metric stability: Elek--Grabowski, DOI 10.4171/GGD/623 (not directly invoked, different matrix regime). External originality is unconfirmed. Preserve W99 solved-elsewhere exclusions 1426878,1427141,1427223,1427281 and historical signed receipt 36645. W72 earlier landings retained; fresh signed receipt/API retrieval failed, no duplicate. W120 untouched.

No root proof, no official checker receipt, no READY_FOR_PUBLISH or upstream filing. Next work: use low-rank annihilators to compress all direction squares coherently, or find a high-complexity direction from a rank-list hypothesis. This gives a genuine new alternative in the tilted high-defect regime.
