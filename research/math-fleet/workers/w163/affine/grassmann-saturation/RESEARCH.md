# Exact binary plane-code saturation and a projection barrier for arbitrary adaptive switches

Independent handoff to W163 at checkpoint 9170e03c1623d7e280057737fd3d70969bf149de, generation 14. The owner lease was live; no registry or worker ref is changed. This extends correlated-simplex-moments beyond predetermined offset lists for degrees at least a constant multiple of log N. It is not a solution of Erdős 161(i).

## 1. Exact top two degrees of the binary plane evaluation code

Let V=F_2^d, d>=3. Let G be the set of all 2-dimensional linear subspaces, represented by their unique nonzero decomposable Plucker vector p in exterior^2 V. Let C_j be the space of evaluations on G of Boolean polynomials in the Plucker coordinates of total degree at most j and zero constant term. Then

    C_(d-1) = { f : G -> F_2 | sum_P f(P)=0 },
    C_d = F_2^G.

In particular every proper subset of G has fully independent fair bits under a uniform degree-(d-1) polynomial. On all G the joint law is iid fair bits conditioned on even total parity. The case d=2 instead has C_1 full.

These codes are higher Grassmann codes; their general dimension and duality theory is prior work (M. B. Can, R. Joshua, G. V. Ravindra, Higher Grassmann codes II, Finite Fields Appl. 89 (2023), 102211, DOI 10.1016/j.ffa.2023.102211, especially Theorem 5.3). No novelty is claimed for the code parameters. The elementary proof below gives the exact two degrees and a direct projection application to the present adaptive Ramsey problem, without assuming the general formulas.

### 1a. Every degree <d monomial has even evaluation weight

Reduce powers by Boolean idempotence. A nonconstant squarefree monomial is a graph H on d coordinate indices with a nonempty edge set E(H), |E(H)|<d. For a plane represented by a rank-two 2-by-d binary matrix, the monomial equals 1 precisely when the two columns at each graph edge are distinct nonzero members of F_2^2. Fix any edge uv and require its columns to be (1,0),(0,1). Every plane where the monomial is 1 has exactly one such basis, because GL(2,2) acts freely and transitively on ordered independent pairs. Thus the number of planes counted equals the number of proper three-color assignments on nonisolated vertices with the chosen endpoint colors fixed, times 4 per isolated vertex.

If H has an isolate the number is even. Otherwise, since |E|<d, at least one component is a tree (if all components contain a cycle, each has at least as many edges as vertices). If H is connected it is a tree, and the anchored color count is 2^(d-2), even since d>=3. If H is disconnected choose the anchor edge outside a tree component; this is possible without isolates. That tree contributes 3*2^(v-1), even because v>=2. In all cases the evaluation weight is even. Linear combinations preserve even parity, proving C_(d-1) is contained in the even code.

### 1b. Chart monomials via path products

On the chart p_12=1 write the normalized matrix with first two columns (1,0),(0,1), remaining s=d-2 columns (a_i,b_i). The chart is all F_2^(2s). Its coordinate functions a_i,b_i are Plucker coordinates (up to the harmless interchange of indices); q_ij=a_i b_j+b_i a_j is another Plucker coordinate.

For a squarefree chart monomial M let D be the set of indices where both a_i,b_i occur, and S where exactly one occurs. Let t=|D|+|S|. We prove simultaneously, by induction on ordinary Boolean degree 2|D|+|S|:

* If S is nonempty, M is represented on the chart by a polynomial of Plucker degree at most t.
* If S is empty and D is nonempty, M is represented by degree at most t+1.
* The constant monomial is represented by degree zero.

The case D empty is immediate, as is a single double. For a pure double monomial with D={i_1,...,i_t}, t>=2, expand

    a_(i_1) b_(i_t) product_(j=1)^(t-1) q_(i_j,i_(j+1)).

Every term occupies exactly D. The only term with no repeated chart variable is the desired all-double monomial: the first endpoint forces the first edge orientation, and each internal double forces the next. All other terms have smaller Boolean degree, and have a singleton since support is unchanged. By induction each can be represented with Plucker degree <=t. The displayed product has degree t+1, so subtracting (over F_2, adding) those terms gives the desired bound.

For the mixed case choose a singleton i_0 and order D={i_1,...,i_e}, e>=1. If the selected singleton is a_(i_0), expand

    a_(i_e) product_(j=0)^(e-1) q_(i_j,i_(j+1))

times the remaining singleton variables. The unique term of maximal Boolean degree has singleton a_(i_0) and all doubles on D: the last endpoint and the internal doubles determine all edge orientations. For singleton b_(i_0), use b_(i_e) instead. All other terms have identical occupied support and smaller Boolean degree, hence still at least one singleton; induction applies. The displayed product has Plucker degree e+|S|=t. This proves the claims. Repeated Boolean terms cancel in pairs, which can only simplify the expansion.

Consequently every chart Boolean polynomial has Plucker degree <=s+1; if it lacks the full 2s-variable monomial, its degree is <=s. Indeed a proper pure-double support has size <=s-1 and every mixed monomial has t<=s.

### 1c. Point and pair interpolation

A point indicator on the chart has Boolean polynomial product over all chart variables x of (1+x+x_target); its full monomial has coefficient 1. Represent it in Plucker degree <=s+1 and multiply by p_12. The product is zero outside the chart and has zero constant term. It is the global point indicator of degree <=s+2=d. Every plane has a chart after a linear change of coordinates; exterior-square coordinates transform linearly, preserving degree and the zero constant term. This proves C_d is full.

Any two distinct planes P,Q have a common chart: choose a linear map V->F_2^2 which is an isomorphism on each. If they meet in a line, assign its nonzero vector the same nonzero value and assign the two complementary basis vectors independent values relative to it; if their intersection is zero, assign two bases separately. Extend this map linearly to V; its two independent coordinate functionals extend to a coordinate basis. The sum of their chart indicators has its full monomial canceled, so represents a polynomial of degree <=s on the chart. Multiply by p_12 as above to obtain the global weight-two indicator of degree <=d-1. All even functions are sums of such indicators (fix one base point and pair it with each other selected point). This proves the claimed exact code.

## 2. Pullback of high-degree randomness to arbitrary restrictions

Let X be any N-point subset of an M-dimensional binary affine space, and color triples by f of their direction plane, for a uniform normalized polynomial f of degree at most r in Plucker coordinates. Allow an arbitrary pair switch chosen after observing f. The following result holds uniformly in X: put d=min(M,r+1), and assume d tends to infinity. For every fixed epsilon>0, with probability tending to one, simultaneously for every adaptive pair switch and both colors there is a monochromatic set of size at least

    floor((1-epsilon) sqrt(3 min(log_2 N, r+1))).

In particular degree r>=c log_2 N for fixed c>0 cannot typically beat the quadratic-exponent Ramsey scale, even with completely unrestricted adaptive switches. This fills the large-degree gap in the preceding fixed-offset and high-moment results. The same argument works with any additional fixed triple offset.

Proof: choose a linear projection pi: V -> F_2^d with at least n>=N/(1+(N-1)/2^d) distinct images of X. To see this, choose the d coordinate linear forms independently and uniformly. The expected number of ordered equal-image pairs (including the diagonal) is N+N(N-1)/2^d. For some projection it is no larger than this average; Cauchy-Schwarz on the fiber sizes gives the bound. In case d=M use identity instead. Choose one deterministic representative per occupied fiber, so this subset of X maps bijectively to Y=pi(X). Every distinct triple in the subset has a nonzero plane image. Pullback through exterior^2 pi is a linear substitution in Plucker coordinates, so a normalized polynomial of degree <=d-1 on the projected plane space pulls back to an allowed ambient polynomial of degree <=r.

Take independent uniform ambient f_0 and projected g of degree <=d-1. Then f=f_0+pullback(g) has exactly the same marginal distribution as f_0, since adding any fixed element of its vector space preserves uniform measure. This remains true whether uniformity is defined over coefficient vectors or the resulting evaluation code, using the corresponding linear maps. Conditional on f_0, its values on the selected triples are arbitrary fixed triple offsets. The projected bits are iid conditioned on even global parity, by section 1 (if only a proper subset of planes is represented, the projected bits on that subset are exactly iid). Conditioning on an event of probability 1/2 can increase any failure probability by at most 2.

Apply the universal independent-plane barrier from ../universal-random-barrier/RESEARCH.md to Y, with the fixed offsets: its proof uses the arbitrary fixed-offset version of ../adaptive-switch-barrier/GENERAL_BOUNDED_CLASS.md without alteration. For n tending to infinity the uniform failure bound is at most exp(-Omega(n^(3/2)/(log n)^4)) because max direction multiplicity <=n/2. It gives monochromatic sets of size floor((1-eta)sqrt(3 log_2 n)) simultaneously for both colors and every switch. Transport switches along the bijection with the representative subset. The failure probability in the ambient model is thus at most twice that bound, uniformly over the value of f_0; averaging preserves it.

Since n>=min(N,2^d)/2, log_2 n>=min(log_2 N,d)-1. Also M>=log_2 N, so min(log_2 N,d)=min(log_2 N,r+1). Take eta=epsilon/2 and absorb the constant loss as d grows. This proves the result. The theorem is probabilistic, not a deterministic bound; it does not cover exceptional polynomial choices, r=o(log N) at the full target scale, or arbitrary non-polynomial ensembles.

## 3. Verification and next step

The accompanying audit directly computes normalized evaluation ranks, monomial parity, chart support bounds, and common charts on finite instances. This is a research note, not an official stock-checker submission; analytic proof and Lean helper status must be distinguished. General higher Grassmann codes are published prior work; novelty of this adaptive-switch projection application has not been established. Next: seek a projection or multiscale sampling argument that uses the code dual distance below the saturation degree, or deterministic low-degree structure. The unresolved root comparison remains log R_3(k,k)/k^2. Preserve W99 priority exclusions and prior W72 exact landing; do not submit this note as a root proof.
