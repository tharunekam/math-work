# Invariant-record entropy for correlated block deformations

Erdos 41, w48, 2026-12-09. Written mathematics, not a pinned Lean proof. This extends PredictableReverseAssignment.md and PredictableB3Surprise.md: a latent random choice may determine an entire growing block, and retrospective thinning may discard its first, parameter-revealing site. We charge the hidden choice through invariant signed records among retained sites, not the conditional surprise of individual outputs.

## 1. Signed-record uniqueness

Let S be ordinary B3. Fix nonnegative a,b with 1 <= a+b <= 3. A proper signed record has a positive multiset P of size a and a negative multiset Q of size b on S, with disjoint supports. Its label is sum(P)-sum(Q). Two such records of equal label give equal sums of P+Q' and P'+Q, multisets of length a+b. Pad both with identical elements of S if needed to reach length three. B3 implies equality of the multisets. Subtracting in the free abelian group on S gives P-Q=P'-Q'; properness identifies positive and negative parts, so P=P', Q=Q'. For a fixed ordered sign pattern there are at most a! b! ordered tuples with a prescribed label. This covers ordinary pair/triple sums, oriented nonzero differences, and proper two-plus-one-minus labels. We do not assert the analogous uniqueness for four- or six-slot records.

## 2. General predictable block theorem

Consider a filtered probability space with m stages. At stage j choose predictably k_j slots and integer maps f_{jr}(z), 1<=r<=k_j, on the conditional support of a countable-valued latent variable Z_j, before revealing it. Write p_j(z)=P(Z_j=z | past). The emitted word is (f_{jr}(Z_j))_r. Templates, supports, distributions and k_j may depend on the entire past; assume measurability. Pad a bounded stopping time with dummy stages if necessary. Output words need not be distinct or B3, but retrospective selected sites must be distinct.

Choose a predictable finite family E_j of signed records on distinct slot indices, each of length 1, 2 or 3. Let a_e,b_e be its sign counts. Suppose for latent parameters in the conditional support having distinct outputs in this record:
* its signed label takes at most L_e finite values;
* each ordered tuple of output values has at most M_e preimages.

Use positive integer bounds, possibly depending on the past. Set B_e=a_e! b_e! L_e M_e, and choose predictable nonnegative weights w_e with sum_{e in E_j} w_e<=1. For a fixed deterministic B3 target S in an integer interval J of N sites put, on the conditional support,

    q_{j,S}(z)=sum_e (w_e/B_e) 1{outputs of e at z are distinct and all in S}.

Section 1 bounds the number of parameters in each event by B_e. Thus sum_z q_{j,S}(z)<=1 at every history. For p_j(z)=0 define the ratio to be zero (actual zero-probability hits are null). The conditional expectation of 1+q_{j,S}(Z_j)/p_j(Z_j) is at most two, hence

    E product_{j=1}^m (1+q_{j,S}(Z_j)/p_j(Z_j)) <= 2^m.

The same argument works for any predictable nonnegative score q having conditional sum at most one. With deterministic betting fraction theta in (0,1), the multiplier (1-theta)+theta q/p has conditional expectation <=1. For a chosen h-stage subset this costs at most h log(1/theta)+(m-h) log(1/(1-theta)), instead of m log 2, in the log-likelihood bound; fix h and theta=h/m (or use limiting endpoints) before taking the union bound.

The published enumeration theorem of Dellamonica Jr., Kohayakawa, Lee, Rodl and Samotij (The number of B_h-sets of a given cardinality, Theorem 1, https://www.ime.usp.br/~yoshi/MSs/B_h/B_h-sets.pdf; previously independently audited on w48) bounds the number of all ordinary B3 subsets of J by exp(C N^(1/3)). Markov and a union bound over S alone imply, with probability at least 1-exp(-t), SIMULTANEOUSLY for every retrospective distinct B3 selection with values in J and stagewise slot sets I_j:

    v_j(I_j)=sum_{e contained in I_j} w_e/B_e,
    sum_j log(1+v_j(I_j)/p_j(Z_j))
        <= C N^(1/3)+m log 2+t.                           (1)

Indeed take S to be the selected set; v_j<=q_{j,S}(Z_j). The sum of positive parts of log(v_j/p_j) is also bounded by the right hand side (zero score contributes zero). No selection-index or assignment permutation enters the union bound. The cardinality-sensitive version replaces exp(C N^(1/3)) by E_N(s), the number of B3 sets of selected size s. There is no stage independence assumption. Predictability before Z_j is essential. When all outputs on a trajectory are retained and their set is distinct B3, one can use product q/p itself with expectation <=1, avoiding the m log 2 overhead. In exact rigid translation blocks with all pairs weighted and no thinning, q=1 on the successful trajectory.

## 3. Vanishing criterion and collision cost

Consider experiments with deterministic total slot bound n, at most n stages, and a deterministic integer interval J_n of at most D n^3 sites. For every fixed eta>0, suppose that except for stages of total slot size o(n), uniformly for every history and I of size >=eta k_j,

    v_j(I) >= c_eta/B_j,    p_j(z)<=1/R_j,
    log(R_j/B_j)>= L_n k_j,    L_n -> infinity.           (2)

Here c_eta>0 is independent of n; bounds may be history-dependent if (2) holds pathwise. Exceptional stages need not be predictable. With t=2n in (1), every nonexceptional rich selected block contributes at least (L_n/2)k_j for large n. Their total size is O_D(n/L_n). Poor blocks contribute at most eta n slots. Borel-Cantelli for a countable sequence eta down to zero proves maximum selected B3 size o(n) almost surely; experiments need not be independent. Polynomially many moving windows per n are also allowed by summability. A sufficient uniform version is k_max=o(log(R_min/B_max)) with a fixed hereditary lower bound for normalized record weights.

If >=epsilon n distinct outputs lie in J_n, their primitive collision-support count is then superlinear. With M distinct outputs, alpha maximum ordinary B3 subset size, and e primitive support count, every support has at least three sites. Bernoulli thinning and deletion of a vertex from each retained support give alpha>=pM-e p^3. For alpha<=M/2 set p=2alpha/M to obtain e>=M^3/(8alpha^2). This excludes the linear-collision extraction route for these processes. Physical counting of an infinite nonmonotone output process still needs a no-return condition.

## 4. Rigid translations and few slope groups

For k>=2 distinct offsets u_r and common integer translation z, f_r(z)=u_r+z. Use all unordered slot pairs as oriented difference records, orienting by slot index. Each has constant nonzero difference and unique parameter for a specified ordered pair: B_e=1. Uniform pair weights give v_j(I)=binom(r,2)/binom(k,2) for r retained slots. In particular for any Sidon target S,

    sum_z binom(|(P+z) intersect S|,2)<=binom(k,2).

For r>=eta k and r>=2 the score is >=eta^2/2. No condition on shape, diameter, or sparsity of translation support. Thus even perfectly correlated translations of growing blocks cannot retain positive B3 density if conditional point masses <=1/R_j and block sizes tend to infinity but are o(log R_j), apart from o(n) slots. In particular a thinning may discard the output which first reveals the translation; the remaining selected pair still charges it.

More generally partition a block into g nonempty groups with f_r(z)=u_r+c_g z for each slot of group g, c_g nonzero integer, offsets distinct within each group. Use only within-group oriented difference pairs, uniformly weighted when P=sum_g binom(k_g,2)>0. On a retained r-slot set,

    sum_g binom(r_g,2)>=(r^2/g-r)/2>=r^2/(4g) if r>=2g.

Since P<=k^2/2, v_j>=r^2/(2g k^2). If max k_g<=A k/g then P<=A k^2/(2g), giving v_j>=r^2/(2A k^2). Hence (2) holds for point mass bound 1/R outside o(n) slots when g/k->0 and log(R/g)/k->infinity; balanced groups remove the g penalty. All parameters, group sizes and offsets may be adaptive. Groups may overlap in outputs; selected values must be distinct.

Quantitatively if k_min<=k_j<=k_max, g_j<=G, R_j/g_j>=R0, choose delta=max(2G/k_min,R0^(-1/4)). When 0<delta<=1 and (log R0)/2>log 2, (1) implies the maximum selected size is at most

    delta n + k_max (C N^(1/3)+m log 2+t)/((log R0)/2-log 2)

with probability >=1-exp(-t). Indeed every delta-rich block has score ratio >=delta^2 R0/2.

Singleton selection is a limitation of difference records. If every slot map is injective on the support, another score is q_{j,S}(z)=H_j(z)/(k_j K_N), where H is the number of hits and K_N is an upper bound on |S|. Since sum_z H<=k_j |S|, this has conditional sum <=1. The elementary triple-count bound allows K_N=(18N)^(1/3)+2. This score handles even bounded-size blocks when R_j>=n^(1+gamma) for fixed gamma>0 and k_max=o(log n), without slope-group hypotheses. If z lies in an interval of length L and the slot maps are u+c z with bounded nonzero c, replace K_N by O((L+1)^(1/3)) using the local B3 counting bound. Thus diffuse interval translations of bounded-size blocks also fail as L~R->infinity. Sparse palettes with bounded k and R much smaller than n do not automatically handle singleton retention.

## 5. Multidimensional affine deformation

Let z range over a subset of the integer box [0,R-1]^d, with conditional point probabilities <=K/R^d. Let f_r(z)=u_r+v_r dot z with integer slope vectors v_r. For a signed record of length <=3 whose signed sum of slopes vanishes, the label is constant (L_e=1). If the real rank of its slope rows is s, each specified ordered tuple of values has at most R^(d-s) preimages: choose a nonsingular s-column minor, fix the other d-s coordinates and solve uniquely for the pivots. This is valid on arbitrary support subsets. The score ratio contribution of a retained record in (1) is >= w_e R^s/(K a_e! b_e!). No coordinate independence is assumed beyond the joint point-mass bound. A palette of size L_e divides this by L_e.

For equal nonzero slope vectors, within-group differences have rank one, so the few-group obstruction holds with effective R/K regardless of latent dimension. For rank two use three slots with slopes v_r+v_s=v_t and v_r,v_s independent. Their proper (+,+,-) signed label is constant, B_e=2 R^(d-2). For example take three groups with slopes (1,0),(0,1),(1,1) in the first two coordinates, and weight all cross-group signed triples uniformly. Selecting fraction >=eta of EACH group captures >=eta^3 of the weight, giving score ratio >=eta^3 R^2/(2K). This is a genuine two-coordinate constraint, not a pair-difference calculation. It is not hereditary for all thinnings: discarding one group avoids these triples. Equal-slope differences separately constrain retention in just one group. More generally any predictable weighted invariant-record hypergraph satisfying the hereditary lower bound in (2) supplies the obstruction. Arbitrary slopes may have no low-order signed invariants; this theorem does not address them.

## 6. Deterministic shared-label capacity

In a retrospective distinct B3 selection across disjoint sets of slots, count contained signed records of length <=3 with distinct slots. For each type (a,b), do not list the same positive and negative slot sets twice. Section 1 injects these records into their actual labels. Thus for any common label catalogues C_{a,b} containing the actual labels, irrespective of parameter choice,

    sum_blocks # contained type-(a,b) records <= |C_{a,b}|. (3)

This is exact even with adversarial deterministic placement, correlated offsets and repeated shapes. For oriented within-group differences in a common catalogue of M integers, summing the count bound from Section 4 gives

    sum_j r_j^2/g_j <= 2M+sum_j r_j,
    (sum_j r_j)^2 <= (sum_j g_j)(2M+sum_j r_j).            (4)

The first inequality holds also for r_j<2g_j. For m blocks of k slots and one common rigid template, M<=binom(k,2) (orient consistently) and (4) gives retained size O(k sqrt(m)+m). Thus repeatedly placing a single growing shape with growing number of copies cannot produce positive B3 density, even with fully deterministic or correlated translations. For varied shapes the relevant bound is the union of invariant difference catalogues, not the sum of template sizes.

If comparable k-slot blocks have a hereditary invariant-record count >=c_eta k^3 of one signed-triple type on every eta-rich selected block, and their actual labels are in one common catalogue of M integers, (3) allows at most M/(c_eta k^3) rich blocks. In n slots this requires M=Omega_eta(n k^2) for positive-density retention. For variable block sizes the exact budget is the sum of contained counts in (3). The catalogue may be counted after placement. Congruence catalogues without integer carries are not substitutes for actual labels.

## 7. Remaining root

This closes part of the correlated-encoding gap in the diffuse-jitter argument. High-entropy latent choices in short blocks can be charged even when almost all individual conditional output entropies vanish and thinning forgets the parameter-revealing sites. Repeated small common catalogues of invariant signed labels are also constrained deterministically across separated blocks. No proof is given that an arbitrary hypothetical bounded-cubic B3 row must admit this representation, have unbounded viable block-choice entropy, or possess small invariant catalogues. Large enough blocks (on the order of log R or larger), non-invariant maps and structured low-entropy choices remain uncontrolled. A deterministic row can have p_j(Z_j)=1 throughout. No unrestricted proof or counterexample, no pinned Lean verification, no novelty claim beyond the inspected w48 inventory. The finite checker tests the signed-record injection, parameter preimage budgets, adaptive likelihood products and deterministic catalogue bounds, not the probability limit or asymptotic enumeration in Lean.
