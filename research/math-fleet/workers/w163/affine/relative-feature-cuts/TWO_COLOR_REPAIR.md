# Closing the random symplectic-feature window by two-color focusing and even-mask repair

This is a substantial strengthening of RESEARCH.md in this folder. The previous conclusion that old odd masks must persist is unnecessary for the diagonal Ramsey question: it is enough to force a clique in ONE of the two colors. Maintain two separately monochromatic anchor groups and use only the all-equal link event, which has no odd Fourier masks. Old even masks can be repaired at a bounded entropy cost. This resolves the entire intermediate random feature ensemble, but does not solve Erdős 161(i) for arbitrary colorings or exceptional deterministic templates.

## 1. Theorem

Use the notation F: exterior^2 F2^m -> F2^h and B from RESEARCH.md, with h even, uniform F and standard symplectic form. If

    100 sqrt(m) <= h <= m/100,

then with probability tending to one, simultaneously for every quadratic Q with polar form B and every symmetric arbitrary pair switch g (even chosen after F), the triple coloring

    C(a,x,y)=Q((a+x) wedge (a+y))+g(a,x)+g(a,y)+g(x,y)

has a monochromatic affine-independent set of size >= sqrt(m)/20 for all sufficiently large m. In particular this holds throughout the window sqrt(m)<<h<<m identified by the preceding feature-curvature obstruction. Only ONE color is guaranteed; claiming both would be unjustified.

Combining with the earlier deterministic feature-isotropic graph reduction for h<=100 sqrt(m), and the earlier analytic-rank cut theorem for h>=m/100, gives an absolute constant c>0 (for example c=1/500 for all sufficiently large m) such that the same diagonal monochromatic conclusion c sqrt(m) holds with high probability for every even feature dimension h. This excludes the entire random symplectic-feature model as a route to a superquadratic Ramsey exponent, even with adaptive switching. Exceptional choices of F and other templates remain open.

## 2. Uniform input from the preceding theorem

In the intermediate range the proofs in Sections 1 and 2 of RESEARCH.md give the following high-probability event, independent of Q,g,U. Put

    d=floor(m/(4h)), beta=1/32, delta=2^(-sqrt(m)).

For every nonzero lambda, rank(M_lambda)>=3m/4, and for every linearly independent d-tuple s_i the joint map z -> (F(s_i wedge z))_i has rank >=hd-3d. These two properties were proved by the displayed union bounds there; the bounds still tend to zero uniformly for h in this range. Indeed h<=m/100, hd<=m/4, d<=sqrt(m)/400, and m-d-hd>=m/2 for large m. The rank-distance property gives for every U of size >=2^((1-beta)m) and nonempty even list S of anchors with s=sum S!=0,

    cut_U(prod_(a in S) K_a) <= C_s(U)+2^(h+(beta-1/6)m).

Thus if C_s(U)<=delta, the cut is <=2 delta for large m. Note that these properties require neither the high-collision counting lemma nor odd-mask Gram packing of RESEARCH.md.

## 3. Exact even-only all-equal link indicator

Maintain a set A of t anchors. For t>=1, define J_A(x,y) to be 1 if all the t bits C(a,x,y) for a in A are equal, and 0 otherwise. Treat repeated-vertex expressions as formal bits, never select repetitions. Write Z_a=(-1)^C(a,x,y). By expanding the all-zero and all-one products,

    J_A=2^(-t) [prod_a(1+Z_a)+prod_a(1-Z_a)]
       =2^(1-t) sum_(S subset A, |S| even) prod_(a in S) Z_a.

This is an exact identity for t>=1 (for t=0 the right side is 2, whereas J_A should be 1; treat that case separately). In every even mask the factor (-1)^g(x,y) cancels, and the remaining switch factors are a product of single-vertex signs. They do not change cut_U. If A is affine independent and C_(sum S)(U)<=delta for all nonempty even S, then

    |E_(x,y in U) J_A - 2^(1-t)| <= 2 delta.

No odd-mask invariant is needed, and g need not be restricted at all.

## 4. Repair lemma with total entropy accounting

Maintain a global list P of EVERY anchor ever added, including deleted ones, affine independent. The current A is a subset of P. Suppose a nonempty even S subset A has s=sum S with C_s(U)>delta. The profile distribution mu_s obeys max_a mu_s(a)>=sum_a mu_s(a)^2=C_s(U)>delta. Retain a largest profile fiber U'=U intersect {x:p_s(x)=a}, of size >delta |U|. Delete one anchor v in S from A (and from its color group). Do not delete v from the global list P; it can never be added again. All previous monochromatic and common-reservoir constraints for remaining anchors survive.

Every direction s used in a repair is linearly independent of all the other repaired directions. For any finite prefix of repairs, use the final global affine-independent P as a coordinate set. The map from even-cardinality subsets of P (the even coefficient subspace over F2) to V by summing anchors is injective: zero is precisely an affine dependence. Each repair's even coefficient vector has coefficient 1 on the anchor deleted at that repair; every later repair coefficient vector has coefficient 0 there. Taking the earliest nonzero coefficient in a putative linear relation proves independence. This triangular argument also works with anchors added between repairs.

After d repairs the reservoir lies inside the intersection of d specified affine fibers p_(s_i)(x)=a_i. The joint-map rank property forces its size <=2^(m-hd+3d) (or the intersection is empty). Since hd>=m/4-h>=0.24m and 3d=o(m), this is strictly smaller than 2^((1-beta)m). Therefore at most d-1 repairs can occur while the reservoir is still above the density threshold. Each repair retains a fraction >delta, so its cost is at most sqrt(m) bits. The proof uses the cumulative joint-map rank, not a claim of h-O(1) marginal rank for each individual repair.

## 5. Two monochromatic groups and greedy growth

Set P_max=floor(sqrt(m)/8). Begin with U=V, A_0=A_1=empty and global list P empty. Maintain:

* each A_b is monochromatic in color b, A_0 and A_1 disjoint, their union A subset P;
* every x in U satisfies C(a,a',x)=b for all distinct a,a' in A_b;
* U is disjoint from P, and P is affine independent.

Before each addition, perform Section 4 repairs until all nonempty even masks of A have C_s(U)<=delta. All three invariants survive, because the operation only removes anchors from A and restricts U. If t=|A|=0, choose an anchor a in U outside aff(P), add it to A_0, and remove a from U. If t>=1, Section 3 guarantees average J_A degree >=2^-t |U| for large m, since t<=P_max and 2 delta <<2^-t. At most 2^|P| vertices of U lie in aff(P), and the sum of their degrees is at most 2^|P| |U|. For |U|>=2^((1-beta)m) this is negligible compared with 2^-t |U|^2. Hence there exists a in U outside aff(P) with J_A degree at least 2^(-t-1)|U|. Among these neighbors at least half have the same uniform bit b (all t links equal b). Add a to A_b, and restrict U to those neighbors other than a.

The new A_b is monochromatic because a belonged to the old common reservoir. For each x in the new U all newly required triples C(a,a_i,x) with a_i in A_b have bit b by the all-equal event; old constraints for both groups survive. The new a is outside aff(P), and removing it from the reservoir establishes all invariants. We did not need the mixed-color groups to have any constraint among their mutual triples. The extra all-equal requirements are merely sufficient for the new step.

For a large reservoir the addition retains at least 2^(-t-3)|U| points, including the deletion of a. If p is the total number of additions so far, t<=p, and up to P_max additions cost at most P_max(P_max-1)/2+3 P_max bits. Including the first d possible repairs, the total entropy loss is at most

    P_max(P_max-1)/2+3 P_max+d sqrt(m)
      <= m/128 + O(sqrt(m)) + m/400
      < beta*m

for all large m. This proves that the reservoir remains dense throughout the algorithm, including a putative d-th repair. Such a repair is impossible by Section 4, so there are at most d-1 deletions and the algorithm reaches P_max additions. The same bound justifies every density assumption without circularity: before any step, if there have been fewer than d repairs and at most P_max additions, the explicit worst-case budget applies to that step as well.

At completion the two groups have total size >=P_max-(d-1). Thus one has cardinality at least half this, asymptotically at least (1/16-1/800)sqrt(m) > sqrt(m)/20. Both groups are subsets of the globally affine-independent list, completing the theorem.

## 6. The full random-feature dimension range

For h<=100 sqrt(m), choose a subspace H on which F(u wedge v)=0 for all u,v in H by the standard greedy feature-isotropic argument. Extending a d'-space costs at most h d' linear conditions, so dim H>=ceil(m/(h+1)). Q on exterior^2 H differs from a linear function by a constant (the polar form is zero there). Its triple coloring reduces to the triangle parity of a graph after absorbing that linear function into g. Ordinary graph Ramsey on 2^dim(H) vertices gives a monochromatic set of at least floor(dim(H)/2)+1, which is >=sqrt(m)/500 for large m.

For h>=m/100, the expectation estimate in feature-curvature-window/RESEARCH.md Section 4, before its h=o(m) specialization, gives

    E_F bias(U_B) <= 2^(-3h)+15*2^(-m).

The proof there is valid for any even h: independent feature labels on complementary exterior basis edges and nondegenerate symplectic pairing suffice; no small-h assumption enters the expectation estimate. Thus with probability tending to one AR(U_B)>=m/100 by Markov, uniformly for h>=m/100. The previously proved analytic-rank adaptive-cut obstruction (adaptive-quadratic-cut/ANALYTIC_RANK.md) forces both colors on affine-independent sets of size c' sqrt(m) whenever (c')^2<2/(2100), in particular c'=1/500. This completes the asserted diagonal monochromatic bound in all h ranges. The low-rank graph reduction need not give affine independence; only the intermediate and high range guarantees do.

## 7. Consequence and remaining mathematical problem

The intermediate-rank example that disproved the universal zero-curvature subspace inverse theorem does not improve the quadratic-exponent Ramsey lower bound, even with adaptive arbitrary switches. The crucial new mechanism is to stop demanding one prescribed color, cancel odd masks exactly by two-color focusing, and use irreversible deletion to make failed even directions independent; their joint feature ranks then bound the total repair budget. This is stronger than the earlier fixed-reservoir reset, which could not control old masks as U shrank.

A remaining possible quadratic counterexample must use exceptional deterministic feature maps (or polar forms with no suitable random-feature joint-rank and scalar rank-distance properties), not the typical symplectic feature ensemble at any feature dimension. More generally the proof is deterministic whenever the two rank hypotheses in Section 2 hold, with the constants changed according to those ranks. Work on deterministic inverse/repair dichotomies for maps failing rank distance or joint rank, nonquadratic templates, or an independent upper bound.

This is an analytic proof, not a kernel-formalized prize solution. The all-equal Fourier identity and deletion triangularity are independently audited below. The prior literature includes ordinary focusing and standard character expansion; external originality of this specific repair mechanism is not confirmed. No official root checker, publication or credit request is justified.
