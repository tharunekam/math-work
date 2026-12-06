# Puncture-resilient signed cycle covers (generation 21)

Auxiliary finite result for the Erdős 165 research line. This is not an asymptotic formula, a prize solution, or a literature priority claim. It uses deletion and splitting together, rather than any hypothesis on occupancy.

## Robustness under exterior punctures

Use the construction and notation of SignedCycleSpace.md, initially with no puncture. Let H be triangle-free, a=alpha(H), n=|H|, M(a)=R(3,a+1)-1, s=M(a)-n, X the split set, O=V(H)-X, and b=|X|-s>0. Work in the binary edge-coordinate space V indexed by edges incident to X. Candidate witnesses are (a+1)-sets W with W-X independent; C_W is the cycle space after contracting W-X to one fixed-label root. Include zero spaces. An exterior support S(C) consists of vertices in O incident to any coordinate edge occurring with nonzero coefficient in some vector in C. Thus C⊆C_W implies S(C)⊆W-X.

Let F be the inclusion-minimal distinct cycle spaces among the candidates. Fix a signing f in V*. Write F_f={C in F:f|_C=0}. For every Y⊆O of size <b, the split graph with Y deleted has n+|X|-|Y|>M(a) vertices and is triangle-free. Restrict the original signing to its surviving coordinates. An independent set of size a+1 gives a candidate W avoiding Y with f|_{C_W}=0, by the exact cycle-space criterion. Choose a minimal C⊆C_W; then C∈F_f and S(C)∩Y=empty. In particular:

    for every signing f and every Y⊆O with |Y|<b,
    some C in F_f has S(C) disjoint from Y.                   (1)

This is a necessary condition, not an equivalence: a cycle space avoiding Y in its support need not have a witness avoiding Y. Taking Y empty only gives the old single-cover condition.

If every member of F_f has nonempty exterior support, its support hypergraph has transversal number at least b. In particular |F_f|≥b (choose one exterior support vertex from each admitted member), and for fixed Y0⊆O of size y<b there must be at least b-y admitted members whose support misses Y0. Otherwise choose one vertex per such member and add them to Y0; this contradicts (1). Thus a signing private to a single exterior-supported member of the FULL compressed family is impossible when b≥2. This does not exclude privacy in an irredundant subcover that omits other admitted members.

## Conditional fiber and mixed puncture count

Let F_int={C∈F:S(C)=empty}, B be any subspace containing sum_{C in F_int} C, and let f0 avoid every member of F_int. (If no such f0 exists the following conditional test makes no assertion.) Consider the affine fiber A=f0+B^perp. All its signings avoid F_int. For C∈F-F_int let d_C=dim((B+C)/B). As in PrivateSigning.md, the probability in uniform A of f|_C=0 is zero if f0 is nonzero on C∩B, and otherwise 2^(-d_C). Apply (1) and the preceding b-y multiplicity bound to each f∈A and each y-subset Y⊆O. Average first over f, then Y, independently. With m=|O| and 0≤y< b, y≤m, this gives

    sum_{C∈F-F_int, f0|_(C∩B)=0}
      2^(-d_C) * choose(m-|S(C)|,y)/choose(m,y) >= b-y.       (2)

The binomial numerator is zero when there are too few vertices. The derivation is exact finite counting. In particular with independent X and no zero candidate space, every nonzero C has nonempty exterior support (all signed coordinates meet O), B=0, and

    sum_{C∈F} 2^(-dim C) >= b.

Compress the common kernel as in SignedCycleSpace.md, with d=dim(sum F), when d>0. All nonzero dual functionals must admit at least b members, so

    sum_{C∈F} (2^(d-dim C)-1) >= b*(2^d-1).                (3)

The rank-extremal case has b=|X|. Equations (2)–(3) strengthen the earlier single-cover counts by using the available deletion budget. As a purely algebraic strict example, the three distinct lines of F2^2 cover under annihilation, but each nonzero functional admits just one; with all three exterior supports nonempty this would fail (3) for b=2. This is not a realization by a rank-extremal graph.

## Empty-support classes and weighted puncture costs

The zero-space case cannot be ignored (in particular it makes inclusion-minimal compression trivial). An alternative bound uses all distinct candidate spaces, grouped by equality instead of inclusion. For C let q(C) be the minimum cardinality of an exterior puncture hitting W-X for EVERY candidate with C_W=C; take q(C)=infinity if impossible. Whenever |X|≤a, each W-X is nonempty and q(C) is finite. If S(C) is nonempty then q(C)=1, since any vertex in S(C) belongs to every witness in that class. For any signing f, all its lifted candidates lie in classes on which f vanishes. Taking a hitting set for each admitted class, then their union, must use at least b vertices, otherwise no oversized witness remains after puncturing. Consequently

    sum_{C: f|_C=0} q(C) >= b.                              (4)

If |X|≤a, uniform averaging (with all distinct spaces, not just minimal ones) gives

    sum_C q(C) * 2^(-dim C) >= b.                           (5)

For independent X, the only internal-only space is zero; its candidate class consists precisely of those W whose induced edges form stars centered in W-X (each split vertex has at most one neighbor in W-X). If that class is present and has transversal number q0<b, choose an actual minimum puncture Y0 hitting it. All surviving candidates now have nonzero space with exterior support. Apply (2)–(3) to the surviving compressed family and budget b-q0. This handles the zero-space obstruction without erroneously counting a zero space as an exterior-supported one. If q0≥b, this method alone gives no contradiction. A witness entirely in X or an unavoidable internal-only cover also prevents this test from proceeding.

## Scope

The graph-level inequalities follow from the exact signed split and cycle-space proofs already recorded, without any occupancy assumption. The separate Lean module formalizes the finite support-hitting argument and weighted class bound with explicitly given finite punctures. The graph application, conditional affine dimension and averaging calculations are mathematical proofs, not claimed fully kernel-checked in this module. The root remains open: no argument yet ensures a split set for which (2), (3) or (5) is violated. Finite audits are regression evidence, not a proof of an asymptotic theorem.

Finite audit readback: 442 graphs, 12,713 split instances, 126,430 signings, 1,486,417 actual split-rank comparisons, 937,748 support survival checks, 126,430 weighted class checks, 10,998 residual multiplicity checks, 16,586 conditional-fiber counts, 51,732 mixed count identities and 2,556 positive-budget mixed inequalities, all passed. Importantly, all 2,450 oversized instances in this audit have an empty-support minimal cycle space, and none of their zero classes had a finite puncture cost below the oversized budget. Hence the strong no-zero-space specialization was not exercised on an oversized graph; the general support and weighted bounds were checked, including nontrivial refined affine fibers. This is a real remaining obstruction, not evidence that the method closes the Ramsey bound.
