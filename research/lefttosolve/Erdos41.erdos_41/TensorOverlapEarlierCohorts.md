# Tensor overlap matching across logarithmically many earlier cohorts

Continuation of InverseAgeNativeStencil.md (5670f9b51ef4c28e3b485a3b548786fe8df4bd92). The earlier common matching kept constant overlap density in each cohort, using a multicolour Ramsey bound and a log N/log log N horizon. Here the overlap threshold may decrease with the number of cohorts. This allows almost all drivers to be paired simultaneously across a full logarithmic band of earlier shells, with polynomially many disjoint exact anchor comparisons in EVERY shell and constant relative overlap in most shells. No root resolution.

## 1. Exact product packing

Let P be a set of s distinct integer drivers. Let T_j (1<=j<=k) be finite nonempty sets of integers, M_j=|T_j|. Choose an interval I_j containing every T_j+a for a in P, of W_j integer positions. Write δ_j=M_j/W_j, Δ=∏δ_j, M=∏M_j, W=∏W_j. For a,b in P set L_j(a,b)=|(T_j+a)∩(T_j+b)|.

Join a≠b if ∏ L_j(a,b) >= M²/(2W). Every independent set of this graph has size r<=2/Δ-1. Indeed, write U_a=∏(T_j+a) inside ∏I_j. Every |U_a|=M. For r independent vertices the sum of the squares of the covering multiplicities on this product box is at least r²M²/W by Cauchy–Schwarz, and at most rM+r(r-1)M²/(2W) by expanding the same sum and using independence. Rearranging proves the claim, including r=1. A maximal matching therefore leaves at most 2/Δ-1 drivers unmatched. No assumption that the translated sets in different coordinates have independent arithmetic behavior is required; only the cartesian product of the label boxes is used.

For each matched pair let f_j=L_j/M_j. Then ∏f_j>=Δ/2. Since f_j<=1, each f_j>=Δ/2. More strongly, Σ_j log(1/f_j)<=log(2/Δ). If δ_j>=δ>0, then for any η in (0,1), all but at most ηk cohorts have f_j>=exp(-(log(1/δ)+log(2)/k)/η). Indeed the number of exceptions times the displayed logarithmic threshold is bounded by the sum of the deficits. Thus a single matching gives a polynomially small (not necessarily constant) relative overlap in every coordinate, and an absolute positive fraction in most coordinates.

The proof works with arbitrary subfamilies of the label sets, including marked restrictions and vertex erasures made before selecting the matching. It is different from merely selecting a single common stencil of size sΔ: almost all vertices are matched when Δs tends to infinity.

## 2. Exact disjoint anchors for genuine B_h parents

Suppose P is part of an ordinary integer B_h set, and each T_j consists of physical h-sums of distinct old sites drawn from a cohort E_j of m_j sites. All cohorts are mutually disjoint and disjoint from P. The h-sum labels are unique as unordered multisets (including if T_j is a prescribed marked subset). For a matched pair a≠b, every common label gives an equality
a+u_1+...+u_h=b+v_1+...+v_h.
The two old words have disjoint supports. Otherwise cancelling one common old anchor gives an ordinary h-sum equality in which driver a occurs on the left but not on the right, contradicting B_h. For any old site, the number of common labels using it on either side is at most 2 m_j^(h-1), by specifying the other h-1 old sites in that word. Thus greedily deleting anchors used by previous comparisons loses at most 2 m_j^(h-1) labels per forbidden site, uniformly over all pairs.

In cohort j we can assign R_j comparisons to each of the at most s/2 matched pairs, ALL 2h old sites of each comparison disjoint from every other comparison in that cohort, whenever
2h s R_j m_j^(h-1) < Δ M_j/2.
Before any choice at most h s R_j old sites have been used. The strict inequality leaves at least one unused common label. Different cohorts are disjoint, so the choices may be made independently there. Drivers recur intentionally, once for each associated comparison. For M_j >= c m_j^h it suffices to take R_j=floor(c Δ m_j/(8h s)), whenever this is positive. This is a genuine set-of-sites assignment, not only a count of labels or weighted edges.

## 3. The all-rank cubic application

Assume a hypothetical ordinary infinite B_h row with a_i<=D i^h at every positive rank. Fix 1-1/h<β<1 and set e=hβ-h+1>0, g=β-e=(h-1)(1-β)>0. Among ranks [N,2N) choose a physical interval of length ceil(N^(hβ)) containing at least c_D N^e drivers (partition the containing interval of length O_D(N^h)). Keep s=floor(c_D N^e) of them. For every dyadic earlier cohort [m,2m) with N^β<=m<=N^γ, where β<γ<1 is fixed, take h disjoint roles of comparable size and all rainbow h-sums. The B_h property gives M_j>=c_h m^h and W_j<=C_(D,h)m^h, since the driver diameter is O(N^(hβ)). Consequently δ_j>=δ(D,h)>0; the same is true after arbitrary positive-fraction erasures within every role, with a changed constant.

Choose λ>0 with λ<min(e,g)/3. Choose γ>β close enough to β that k log(1/δ)<=λ log N for every sufficiently large N, where k is the number of all dyadic cohorts in [N^β,N^γ] (k=(γ-β)log N/log 2+O(1)). Then Δ>=N^-λ. A single matching leaves O(N^λ)=o(s) unmatched drivers and allows R_j>=c' N^(g-λ) disjoint anchor comparisons per matched pair in EACH earlier shell, for sufficiently large N. In particular one may use the same integer R=floor(N^(g-2λ)) in all shells. For each pair all but an arbitrary prescribed fraction η of the shells also have a constant relative overlap bound as in section 1. This replaces the log N/log log N constant-threshold matching horizon by a full logarithmic band with explicit disjoint witness multiplicity. For h=3 the exponent is e=3β-2 and g=2-2β. Earlier ranks are polynomially separated from the drivers.

## 4. Exponential dependence cannot be discarded for arbitrary hereditary local cohorts

Here are genuine finite integer B3 examples with s=2^k drivers, k old cohorts of constant local label density, and NO pair with a common label in all k cohorts. The lower-density constant is absolute, independent of k. These do not satisfy an all-rank cubic bound.

For k>=2, set s=2^k and choose a prime q with s<=q<2s, q>3. Take driver sites
t+B[t²]_q+B²[t³]_q, 0<=t<s, B=8s,
where [ ] denotes least residue. The digits of triples do not carry. Equality gives the three field power sums, and Newton identities (q>3) give identical multisets. Hence the drivers are B3, have span O(s³), and are pairwise distinct mod s. They are initially the old seed.

To graft a cubic-size fresh block onto ANY finite B3 seed in [0,V], choose a prime p>max(V,s,5) and B'=16p. Adjoin the p sites
4p+[t³]_p+B'[t²]_p+B'²t, 0<=t<p.
The low digit of any triple with a fresh sites is in [4ap,4ap+3p), disjoint for a=0,1,2,3; no digit carries. The upper two field power sums recover one or two fresh parameters, and for three fresh parameters the lower digit gives the third power sum. After canceling fresh parameters, old uniqueness follows by padding to three if necessary. Thus each graft preserves exact ordinary B3, has p sites and span O(p³) with absolute constant. Iterate k times, using the full previous union as seed.

For cohort j=0,...,k-1 partition residues modulo 2^(j+1) into intervals of at most w=floor((2^j-1)/3)+1 successive residues. At most six intervals suffice, since w>=2^j/3. Keep a most frequent interval, at least p/6 sites, and split it into three comparable roles. Their rainbow triple sums T_j have residues in a cyclic interval of diameter <=3(w-1)<2^j, so T_j is disjoint modulo 2^(j+1) from its translate by 2^j. This argument includes j=0, where w=1. Role sizes and unique triple labels give |T_j|>=c p³ for sufficiently large p, while the width W_j after adding any driver is O(p³), since p>s. Thus δ_j>=δ_0>0 uniformly in k, including after the fixed physical translation of all drivers described next.

Shift the initial driver block past every cohort by adding a common integer T>3V where V bounds the entire union before this shift. Equal triples after the shift must have the same number of shifted drivers, because their unshifted totals are in [0,3V]. They reduce to a genuine old triple equality. This gives a true integer B3 row with later drivers; their differences and span are unchanged.

For any two different drivers their difference is nonzero modulo 2^k. For its 2-adic valuation j<k, the gap equals 2^j modulo 2^(j+1). The associated cohort has L_j=0. Hence the product graph has no edges and all 2^k drivers are unmatched. In particular, no hereditary universal bound polynomial in k can replace exponential dependence on k even for genuine B3 with uniformly positive local cubic label densities. The primes used in the construction can be extremely lacunary; the example provides no compatible bounded-price nested prefixes and no counterexample to Erdos 41.

## Verification scope

The accompanying deterministic exact regression checks the finite product bound and maximal-matching deficit, actual signed comparisons and anchor incidence in ordinary integer B3 donors, the residue exclusion for all distinct binary driver classes, and the genuine finite graft formula at small primes. The growing-horizon and arbitrary-k construction are written mathematical arguments, not Lean kernel results. The main unresolved question is whether the necessary simultaneous stencils force a B3 collision using integer site identities across cohorts rather than just independent capacity or support assignments.

## 5. Coherent groups of growing arity, not independent pairs

The product argument also supplies genuine common centers of t drivers at once (rather than pair comparisons with unrelated centers). For an integer t>=2, put a t-hyperedge on the driver set if the product of its t-way intersection sizes across the k cohorts is at least M Δ^(t-1)/2. Every hypergraph-independent set has fewer than 2t²/Δ vertices. Indeed, for r>=2t²/Δ distinct drivers, let c_z be the covering multiplicities of their product sets on the W-position product box. Its average is rΔ. Counting ordered distinct t-tuples over each position gives
    Σ_z (c_z)_t >= Σ_z (c_z-t+1)_+^t >= W (rΔ-t+1)^t.
The first inequality holds for every nonnegative integer c_z (the falling factorial is zero when c_z<t). The second is Jensen's inequality for the convex function (x-t+1)_+^t. There are at most r^t ordered tuples. The average t-way product intersection is at least
    W Δ^t (1-(t-1)/(rΔ))^t >= M Δ^(t-1)/2,
by Bernoulli's inequality and rΔ>=2t². Thus at least one t-hyperedge exists. A maximal disjoint hyperedge packing leaves fewer than 2t²/Δ vertices uncovered. This is a hypermatching, not a clique in the pairwise overlap graph; each group's intersection is simultaneous.

Every group then has t-way intersection size at least M_j Δ^(t-1)/2 in each coordinate, and the sum of its relative logarithmic overlap deficits is at most (t-1)log(1/Δ)+log 2. At a common center in cohort j, the t equal (h+1)-sum representations have pairwise disjoint old supports, by exactly the cancellation in section 2. Any fixed old site excludes at most t m_j^(h-1) common centers for a given group. One can therefore assign R_j separate common centers to EACH group with all old supports globally disjoint in cohort j as long as
    h t s R_j m_j^(h-1) < M_j Δ^(t-1)/2.
The t drivers are the shared stencil, reused deliberately in each center and cohort.

For the rank application of section 3, take any k>=1 dyadic cohorts above N^β and below N^γ, with δ_j>=δ and t=t(N)>=2. If t k <= c_0 log N, for a sufficiently small positive constant c_0(D,h,β), then the leftover bound is O(t² δ^-k)=o(N^e), and one can assign at least floor(N^(g/2)) common centers per group in every cohort. To see this, choose c_0 log(1/δ)<min(e,g)/4, so δ^-k<=N^(e/4) and Δ^(t-1)>=N^(-g/4). Also t=O(log N), and s=O(N^e), m_j>=N^β. The strict greedy inequality then holds for R_j=floor(N^(g/2)) for all large N. Thus a fixed arity can operate throughout a short full logarithmic band, or for a fixed number of earlier scales the arity itself can grow proportionally to log N. A range of intermediate growing arities and growing scale counts is possible. The result constrains coherent common centers, not merely independent pairwise edges, and requires no additional density hypothesis beyond the hypothetical cubic parent.

The lacunary residue obstruction also extends to arbitrary t. Use s=(t-1)2^k initial drivers with first digit their distinct parameter in [0,s), a prime q in [s,2s) and base 8s. Exactly t-1 of the driver parameters lie in each class modulo 2^k. Run the same graft and residue filter construction. Any t distinct drivers contain two differing modulo 2^k; their first differing binary digit gives a cohort in which even their pair intersection is empty. Consequently there are NO t-hyperedges despite the uniform positive local density. This proves a lower bound (t-1)2^k on the maximum possible hereditary uncovered count. It does not prove the exponent or constants in the general upper bound optimal.

No cancellation of the common-center (h+1)-sum relations across distinct cohorts has been derived. This stronger coherent condition is a new necessary test, not a solution of the radius game.
