# Deletion-critical cut matching and exchange-component interactions

This is a deterministic auxiliary result for the unfinished Erdős 165 root, not an asymptotic equivalent or a prize solution. It attacks deletion-criticality rather than another unrestricted occupancy inequality. It uses only the existing upper coefficient 1 of Shearer and the deletion comparison in CriticalSubgraph.md. The matching–vertex-cover identity is König's theorem, not a novelty claim.

## Exact finite cut profile

Let H be a finite triangle-free graph of order n and independence number a. Let f be increasing on the nonnegative integers, and suppose H satisfies the deletion comparison

    |D| >= f(a) - f(alpha(H-D))                         (DC)

for every vertex set D. Write U(s) for any valid universal upper bound on the order of a triangle-free graph of independence number s, with U(0)=0. Define

    D_a(s) = f(a)-f(a-s),
    B_a(s) = D_a(s)-U(s),
    Phi_a(x) = max{ U(s) : 0 <= s <= floor(a/2), B_a(s) <= x }.

The last maximum is nonempty for x>=0, since s=0 is admissible.

A separation is a partition A,X,B of V(H) with no edges between A and B. Put s=min(alpha(H[A]),alpha(H[B])). The two independence numbers add to at most a, so s<=a/2. Name the side of independence number s as A. Deleting A union X leaves B of independence number at most a-s. Monotonicity and (DC) imply

    |A|+|X| >= D_a(s),     |X| >= B_a(s).                (1)

This is true also when s=0. In particular the smaller-independence side has order at most Phi_a(|X|). No assertion about the independence number of a smaller-order side is required.

For any cut T,V(H)-T let q=min(|T|,n-|T|) and m be the maximum size of a matching of edges across the cut. Treat the crossing edges as a bipartite graph. König gives a vertex cover X of these edges with |X|=m. The surviving two sides A=T-X and B=(V(H)-T)-X are anticomplete. Each has at least q-m vertices. Apply (1) to the side of smaller independence number s, yielding

    q-m <= U(s),  m >= B_a(s),  q <= m+Phi_a(m).        (2)

In fact if a set Z of z vertices has already been removed and q' is the smaller order of the two cut sides in H-Z, the matching m' across this residual cut obeys

    q' <= m'+Phi_a(m'+z).                              (3)

Use the residual cut cover of size m' together with Z as X in the original graph. The conclusion is independent of whether H-Z is itself deletion-critical.

## Uniform asymptotic expansion

Take f(s)=c s^2/log(s) for s>=3, with a fixed c>1/2 and an increasing extension to small integers. Suppose a sequence of deletion-critical potential counterexamples has a->infinity and n>=f(a). The known triangle-free upper bound gives n<=(1+o(1))a^2/log(a). Set F=a^2/log(a).

There is a universal order envelope U with U(s)<=(1+o(1))s^2/log(s) as s->infinity and U(0)=0. Uniformly for integers 1<=s<=a/2,

    D_a(s) = (c(2-s/a)+o(1)) a s/log(a),
    U(s) <= (s/a+o(1)) a s/log(a).

For the first formula integrate f'(u)=c(2u/log(u)-u/log(u)^2) over [a-s,a], on which log(u)=log(a)+O(1). For the second, bounded s give o(a s/log(a)); s<=sqrt(a) and s growing give s log(a)/(a log(s))=o(1); sqrt(a)<s<epsilon*a give this ratio at most 2epsilon; s>=epsilon*a have log(s)/log(a)->1 uniformly. Let epsilon decrease to zero. This proves uniform error bounds rather than a pointwise approximation at an unspecified s.

Consequently

    B_a(s) >= (2c-(c+1)s/a-o(1)) a s/log(a)
             >= kappa a s/log(a)                      (4)

for all 1<=s<=a/2 and all sufficiently large a, where kappa=(3c-1)/4>0 is one valid fixed choice. In the special regime s=o(a), U(s)=o(a s/log(a)) uniformly and B_a(s)>=(2c-o(1))a s/log(a).

Three consequences follow.

* Every separator X of size o(n) has a side of independence number o(a) and order o(|X|), unless that side is empty. Indeed (4) gives s=O(|X|log(a)/a)=o(a), and the uniform estimate for U(s) combined with (4) gives U(s)=o(|X|). In particular deleting o(n) vertices leaves one component of order n-o(n). Otherwise group the components into two sides each of order Omega(n), contradicting the separator estimate. The grouping assertion follows by taking the largest component if it has linear size and its complement also has linear size, or accumulating smaller components until a fixed positive fraction of n is reached.
* For every cut whose smaller side q is o(n), its crossing graph has a matching of size (1-o(1))q. Apply (2), noting m<=q=o(n). If s=0 then q<=m; otherwise s=o(a), U(s)=o(m) as above, so q<=m+o(m). All cuts with both sides of order Omega(n) instead have m=Omega(n), since m=o(n) would give q<=m+o(m)=o(n). The same arguments show that if q'>>z and q'=o(n) in (3), then m'>=(1-o(1))q', provided z=o(n). If q'=Omega(n) and z=o(n), then m'=Omega(n). Here q'>>z means z/q'->0.
* A sufficiently small cut has a matching saturating its smaller side exactly. In (2), if m<min_{1<=s<=floor(a/2)} B_a(s), then only s=0 is admissible. The uniform estimates imply that this minimum is at least (2c-o(1))a/log(a): for s bounded use the first-order formula; for s growing use (4), which is larger than this scale by a diverging factor. Thus for every fixed eta>0 all cuts with q<=(2c-eta)a/log(a) are saturated by a matching for sufficiently large a.

For a normalized description let Q=q/F, M=m/F and x=s/a. Along a convergent subsequence (1)-(2) and the uniform envelope give Q<=M+x^2+o(1) and M>=2cx-(c+1)x^2-o(1). In particular Q<=M+(M/kappa)^2+o(1). This supplies a positive lower bound on normalized crossing matching size at every fixed positive cut fraction. None of these statements supplies a contradiction with the known Ramsey lower-bound constructions.

## Application to active exchange cuts

Use E_{S,r} and its component capacity inequality from NearMaximumExchangeComponents.md. Let S be any maximum independent set, let C be any union of its active exchange components and w=|C intersect S|. The capacity inequality for every independent I of size at least a-r says |I intersect C|<=w and |I outside C|<=a-w. Therefore

    alpha(H-C) <= max(a-r-1,a-w) = a-min(r+1,w).

This proves a useful strengthened form of the previous closed-set hitting implication, also when w<=r. By (DC),

    |C| >= D_a(min(r+1,w)),
    n-|C| >= D_a(min(r+1,a-w)).                        (5)

In the original graph H the components of the active matching graph need not be anticomplete. They must, however, have strong actual interactions:

* Suppose r/log(a)->infinity, r=o(a) and both w,a-w>=r+1. The two sides of the cut have order at least D_a(r+1)=(2c+o(1))a(r+1)/log(a), by (5). Removing S costs a=o(D_a(r+1)) vertices. Apply (3) to this outside-only cut. If its smaller side is o(n), it has an almost saturating crossing matching. If its smaller side is Omega(n), it has a linear-size crossing matching. Applying this dichotomy along subsequences proves uniformly that there exist at least (2c-o(1))a(r+1)/log(a) vertex-disjoint actual H-edges between the two sides, with both endpoints outside S.
* If r/a->theta>0 and both w/a and (a-w)/a are bounded away from zero, (5) gives two sides of order Omega(n), and removing S=o(n) does not change this. The outside-only cut has a matching of order Omega(n).

Thus even if the active exchange graph separates, its macroscopic capacity groups cannot be treated as nearly disconnected vertex blocks in the actual graph. At mesoscopic scales well above log(a), they have a large matching of interactions that lies entirely outside the reference maximum set. A successful component-size bound must handle these interactions; neither a small separator nor a weakly joined collection of components is an available model for a deletion-critical counterexample.

## Evidence and limitations

CutExpansion.lean is a candidate for the finite deletion-bound and cut-cover cardinality lemmas. It is a research module, not OMA.solution, and is not described as compiled until the pinned compiler receipt exists. The independent finite audit enumerates the labelled triangle-free graphs through six vertices, checks the exact separation inequalities, computes cut matchings by recursive search and vertex covers by exhaustive enumeration, and independently enumerates all matchings witnessing active edges. It uses five quadratic comparison functions and the elementary envelope U(s)=s(s+3)/2, proved by deleting a closed neighborhood of degree at most s and inducting on s. These tests audit only the finite identities; the asymptotic argument above is mathematical reasoning and remains an auxiliary result. The exact cash-prize root is open.

Next: study what triangle-freeness forces on the outside-only matching interactions between active components, not the existence of macroscopic active components alone.
