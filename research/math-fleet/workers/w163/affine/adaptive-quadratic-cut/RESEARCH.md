# Uniform adaptive-switch obstruction for random quadratic Plucker templates

Research handoff, not a prize proof or a submission. Parent: 32da056c756fb0e8c8a6e2715df493a8f7410f1b (rank-degree isolation). The live W163 owner in generation 16 retains integration and delivery. CONTROL at inspection had expiry 2026-12-08T11:50:45Z and no offered scope for this particular computation. This is a disjoint-path proposed handoff, not a second root claim. No writes to live owner/registry. The prior fixed-offset moments and polynomial row-rank obstructions do not cover the arbitrary switches below.

## Main theorem

Let V=F2^m, N=2^m, W=exterior^2 V. Draw a uniformly random alternating bilinear form B on W (all off-diagonal entries in a basis independent fair bits). With probability 1-o(1) over B, the following holds simultaneously for EVERY Boolean polynomial Q:W->F2 of degree <=2 with polar form B and EVERY symmetric pair switch g:V^2->F2. For each fixed c<1/sqrt(8), the triple coloring on distinct vertices

    C(a,x,y)=Q((a+x) wedge (a+y))+g(a,x)+g(a,y)+g(x,y)

has affine-independent monochromatic sets of BOTH colors of cardinality >= floor(c sqrt(m)). The switch and affine-linear part of Q may be chosen after B, with no rank, entropy or degree restrictions. In fact the statement holds simultaneously on every restriction X with |X|>=2^((1-beta)m), for fixed beta>=0 and c>0 satisfying c^2+2 beta<1/8.

This closes the typical random quadratic template regime, including adaptive high-rank switches, at the required order of magnitude. It does NOT rule out exceptional deterministic B, higher-degree nonrandom templates, arbitrary triple colorings, or decide the prize root. No external originality assertion.

## 1. Cut norm and uniform even masks

For a real matrix M indexed by V^2 use normalized norm

    cut(M)=sup_{|f|,|h|<=1} | E_{x,y} M(x,y) f(x) h(y) |.

All averages uniform unless specified. Multiplication by vertex signs f0(x)h0(y) preserves cut. For sign matrices, twice Cauchy-Schwarz gives

    cut(M)^4 <= E_{x,x',y,y'} M(x,y)M(x',y)M(x,y')M(x',y').

Indeed the first Cauchy-Schwarz in x removes f and introduces y,y'; the second in (y,y') removes h(y)h(y') and introduces x'. The right side is nonnegative (average of squares).

Set K_a(x,y)=(-1)^Q((a+x) wedge (a+y)). In char 2,

    (a+x) wedge (a+y) = x wedge y + a wedge (x+y).

For any even-size list S of anchors, put s=sum_{a in S} a. The parity of Q evaluated at these planes is

    P_s(x,y)+H(x+y),
    P_s(x,y)=B(x wedge y, s wedge (x+y)),
    H(w)=sum_{a in S} Q(a wedge w).

The constant term cancels in the even sum, and H has Boolean degree at most two. Thus it suffices to bound the cut norm of (-1)^(P_s(x,y)+H(x+y)) uniformly over every nonzero s and every quadratic H, not just those arising from a particular list. In fact any extra bilinear term in x,y or single-vertex terms are permitted.

Write x'=x+u,y'=y+v. The four-corner mixed derivative of P_s is affine-linear in x,y. Its x-linear and y-linear forms respectively are

    Lx(x)=B(x wedge v,s wedge u)+B(u wedge v,s wedge x),
    Ly(y)=B(u wedge y,s wedge v)+B(u wedge v,s wedge y).

The constant is B(u wedge v,s wedge (u+v)). This follows by expanding separately the terms B(x wedge y,s wedge x) and B(x wedge y,s wedge y), canceling repeated terms. The four-corner derivative of H(x+y) is constant in x,y by degree <=2; the same is true of a bilinear correction. Hence averaging the box expression over x,y at fixed u,v gives zero unless BOTH Lx and Ly vanish identically; on this event its absolute value is at most 1. Define

    D_s = Pr_{u,v}(Lx=0 and Ly=0).

Then cut(product_{a in S} K_a) <= D_s^(1/4) whenever S is even and its sum s is nonzero. In particular every pair K_a K_b, a!=b, obeys this with s=a+b. This bound is completely independent of H.

## 2. Random polar form: uniformly exponential smallness

Fix s!=0 and u,v such that s,u,v are linearly independent. Complete these to a basis e_0=s,e_1=u,e_2=v,e_3,...,e_(m-1) of V. The induced exterior-pair basis of W is an invertible coordinate change; the uniform alternating form remains uniform. For each i>=3 the two equations Lx(e_i)=Ly(e_i)=0 are

    B(e_i wedge v,s wedge u)+B(u wedge v,s wedge e_i)=0,
    B(u wedge e_i,s wedge v)+B(u wedge v,s wedge e_i)=0.

The first summand of each equation uses a distinct unordered pair of exterior-basis vectors; it occurs in no other displayed equation, including every second summand. Thus these 2(m-3) linear equations on the random independent polar entries are independent. The chance that BOTH forms vanish is at most 2^(-2(m-3)).

For fixed s, at most 6N ordered pairs (u,v) have s,u,v dependent: at most 2N with u in span(s) and at most 4N others with v in span(s,u). Their contribution to D_s is at most 6/N deterministically. The expected contribution from the remaining pairs is at most 64/N^2. Markov's inequality and union bound over at most N nonzero s give, for every fixed delta>0,

    Pr[ exists s!=0 with D_s>6/N+N^(-1+delta) ] <=64 N^(-delta).

Consequently for any fixed gamma<1/4, with probability tending to one all even masks with nonzero sum have cut <=eta=N^(-gamma), simultaneously for all Q with this B and all quadratic corrections. This is a bound on the polar form alone; no union over switches or anchor lists.

## 3. Odd masks: elementary Gram packing against an arbitrary switch

Fix any sign matrix G, a sign matrix K_T (a product of fixed anchor kernels), and epsilon>0 with epsilon^2>eta. Call a bad if cut(G K_T K_a)>epsilon. For each bad a select functions f_a,h_a with absolute values <=1 attaining positive correlation >epsilon after reversing one sign if necessary. Put v_a=K_T K_a f_a h_a as a vector in real L2(V^2) with normalized inner product. Its norm <=1. For distinct a,b,

    |<v_a,v_b>| <= cut(K_a K_b) <=eta,

since K_T^2=1 and the test functions multiply. Also <G,v_a> >epsilon, ||G||=1. If r bad anchors exist, Cauchy-Schwarz applied to their sum yields

    r^2 epsilon^2 < ||sum v_a||^2 <= r+r(r-1)eta.

Thus r<=(1-eta)/(epsilon^2-eta) <= 1/(epsilon^2-eta). This holds for each fixed T, and for any G even if chosen after all K. The exponentially many potential G need not be union-bounded.

## 4. Greedy embedding with simultaneous link-intersection discrepancy

Fix a switch g, target color b, restriction X. Write G=(-1)^g. Maintain an ordered affine-independent monochromatic set A_t of t anchors and a candidate set U_t contained in X such that every x in U_t satisfies C(a_i,a_j,x)=b for all earlier distinct pairs. Define graph indicator on V^2

    J_A(x,y)=prod_{a in A} 1[C(a,x,y)=b]

(we allow formal loops and repeated vertices; they will not be selected). In addition maintain the invariant that every odd subset S of A satisfies cut(G prod_{a in S} K_a)<=epsilon.

The Fourier expansion of J_A is 2^-t times the sum over S subset A of

    (-1)^(b |S|) prod_{a in S} K_a(x,y)
       * G(x,y)^(|S| mod 2)
       * prod_{a in S} (-1)^(g(a,x)+g(a,y)).

The empty term is 1. The last factor is a vertex-sign product, so it leaves the cut norm unchanged. Every nonempty even subset S of an affine-independent set has nonzero sum (the characterization of affine independence over F2), hence its norm is <=eta. Odd subsets have norm <=epsilon by invariant. Taking epsilon>=eta gives cut(J_A-2^-t)<=epsilon. In particular, for any subsets U,V of the full ambient space,

    |sum_{x in U,y in V} J_A(x,y) - p |U||V|| <=epsilon N^2,
    p=2^-t.

Let U=U_t. Fewer than or equal to 2 epsilon N^2/(p|U|) vertices a in U have J_A-degree into U less than p|U|/2: apply the preceding estimate with the set of such vertices in the first argument. Also exclude aff(A), of size <=2^t. To preserve the odd-mask invariant after adding a, for each even T subset A exclude all a with cut(G K_T K_a)>epsilon. By Section 3 their union has size <=2^t/(epsilon^2-eta). Previously good odd subsets remain good, and the newly created odd subsets are exactly T union {a} with T even. Thus a valid new anchor exists if

    2 epsilon N^2/(p |U|) + 2^t + 2^t/(epsilon^2-eta) < |U|.       (*)

Choose such a and put U_(t+1)={x in U_t:J_A(a,x)=1}. Its size >=2^(-t-1)|U_t|. The newly formed A_(t+1) remains monochromatic because a belonged to U_t, and the new candidate condition is exactly the old conditions plus all C(a_i,a,x)=b. Affine independence is preserved by excluding the affine span. All invariants now hold. Start from A_0 empty and U_0=X; empty link product is 1. Therefore |U_t|>=|X|2^(-t(t+1)/2).

For the parameters take beta>=0, c>0 with c^2+2 beta<1/8. Choose constants alpha,gamma with

    c^2+2 beta < alpha < 1/8,    2 alpha < gamma < 1/4.

On the high-probability event of Section 2 take eta=N^-gamma and epsilon=N^-alpha. For t<=floor(c sqrt(m)), p=2^-t, |U_t|>=N^(1-beta)2^(-t(t+1)/2). Divide (*) by |U_t|. Its first term is bounded by

    2 N^(2 beta-alpha) 2^(t(t+1)+t) = N^(2 beta-alpha+c^2+o(1))=o(1).

The second term is at most N^(-1+beta+c^2/2+o(1))=o(1). The third is at most 2 N^(2alpha-1+beta+c^2/2+o(1))=o(1), since eta=o(epsilon^2), alpha<1/8 and beta+c^2/2<1/16. Thus (*) holds at every step for all sufficiently large m. This proves the theorem. The event depends solely on B, and all subsequent arguments are deterministic, so both target colors and arbitrary adaptive choices of g,Q,X are covered simultaneously.

## 5. Consequence and genuine remaining target

Any sequence of quadratic Plucker templates on full binary ambient spaces beating the quadratic-exponent scale under pair switching must have exceptional polar forms with a nonzero s for which D_s is NOT exponentially small with a fixed exponent uniformly in m. More precisely, if for infinitely many m a family obeys max_s D_s <= N^-lambda for any fixed lambda>0, then the same proof, with gamma=lambda/4 and alpha<min(gamma/2,1/8), forces c sqrt(m) monochromatic sets (c^2<alpha). Thus a hypothetical avoiding sequence must have max_s D_s=N^-o(1) along the avoiding subsequence. This is a structural necessary condition on a bad deterministic B, independent of the pair switch. Investigate large D_s via the simultaneous kernel equations in Section 1, e.g. rank stratification or reduction along a direction s with many degenerate derivative pairs. Unlike earlier low-effective-polar-rank results, the present obstruction applies to typical high-rank polar forms even under unrestricted switches.

The root is still open; this is not a lower bound for unrestricted Ramsey constructions or a proof that all quadratic forms have the stated obstruction. The usual box-norm inequality, Gram/Bessel packing and greedy common-neighborhood embedding are standard. Targeted literature search found related hypergraph quasirandomness and link-graph methods, but did not establish priority of this exact combination; no original-result credit requested. Full theorem is analytic. Finite audits and Lean helper candidates are separate; no official root checker or submission.
