# Sharp floor-affine preservation and a single universal integer tester

Fix h≥2. A B_h set has unique h-term sums up to order, allowing repeated sites. Let α>0 and β∈ℝ. The map n↦⌊αn+β⌋ preserves B_h for EVERY positive integer B_h row precisely in the following cases.

* For irrational α the criterion is α≥h.
* For rational α=p/q in lowest positive terms the criterion is p>h(q−1).

The result is independent of β. The sharp counterpart to the metric dilation from [the original branch update](https://github.com/tharunekam/math-work/commit/ae5acc586e8b9d6d6d13dd817588564a4029df54) holds in a stronger simultaneous form. Starting from ANY finite B_h prefix, there is one infinite B_h extension A detecting every unsafe α and every β. At an unsafe irrational slope a positive proportion of the independent designated site blocks in arbitrarily late stages fail. For h−1≤α<h the proportion for the old-sum discrepancy one is exactly (h−α)^(2h−1)/(2h−1)!. In particular slope three is sharp among universally safe irrational changes of a B₃ row. The constructed tester is sparse and is not an example at critical B₃ growth.

## The safe direction

An equality of two rounded h-sums says α times their old integer sum difference is the difference of two sums of h fractional parts; the two intercept contributions cancel. For irrational α the right side has absolute value strictly less than h. For α=p/q the possible fractional parts lie in a translate of {0,1/q,…,(q−1)/q} contained in [0,1), so the absolute value is at most h(q−1)/q. In the stated ranges the old sums coincide. True B_h then gives the same site multiset on both sides. The conclusion concerns the rounded image as a set; the argument establishes the stronger labeled property.

## Integer stages carrying an arbitrary prescribed discrepancy

Fix d≥1. Take signs r_i∈{−1,1} with h of each among 2h indices, with r_(2h)=−1 and r_(2h−1)=1. Choose K>2h, put c_i=K^(i−1) for i<2h, and c_(2h)=Σ_(i<2h)r_i c_i. These are distinct positive integers. Whenever |m_i|≤h and Σm_i c_i=0, reducing successively modulo K shows m_i=−r_i m_(2h) for every i. Indeed the reduced base-K coefficients have absolute value ≤2h<K.

Let F be the finite row built already. In a stage of length N, assign to t∈{1,…,N} the common integer tag

    G(t)=Σ_(k=0)^(2h−1) b^k t^k,     b>2h max(c_i)N^(2h−1).

Choose distinct integers e_i≥2h for i<2h and take P_i(t)=t^(e_i). Set P_(2h)(t)=Σ_(i<2h)r_i P_i(t)−d. Build the 2h sites z_i(t)=T c_i G(t)+P_i(t), with T>4h(1+max F+max_(i,t)|P_i(t)|), taking max F=0 for an empty prefix. They lie above F. Increase T if necessary so distinct marked sites stay widely separated. Their designated signed old sum is exactly d.

Suppose two h-sums from the union coincide. The terms involving F and the low P-digits have total absolute difference <T, so the signed sum of the c_i G(t) tags vanishes. For each participating t write u_t=Σ_i m_(t,i)c_i. Every moment Σ_t u_t t^k vanishes by the carry-free choice of b, since at most 2h sites participate counting multiplicities. There are ≤2h distinct participating t. The first that many moment identities form a nonsingular Vandermonde system, so u_t=0 separately. At each t the signed multiplicities must therefore be a multiple of r. A nonzero multiple uses at least h terms on EACH side, hence exactly one complete designated comparison uses the entire two h-sums. Its old discrepancy is ±d≠0, a contradiction. If every multiple is zero, cancel all new sites and invoke B_h of F, padding the remaining equal-length sums by a common old vertex if necessary. The empty-prefix case is immediate. The same tag argument (or its two-site specialization) makes every site in a stage distinct. In particular one can choose T to make all gaps within and between designated blocks tend to infinity across stages. A fixed positive α will eventually preserve distinctness of the 2h rounded sites of each bad block.

## Simultaneous irrational slopes and the exact collision frequency

Cycle through every positive integer d infinitely often and let the successive N tend to infinity. For every irrational α and fixed d, the phase vector of the first 2h−1 sites is asymptotically Haar on the (2h−1)-torus in the d-stages, simultaneously as a mathematical statement for all such α. For each nonzero integer character, the highest participating e_i is unique and exceeds the degree 2h−1 of the high tag. Its leading coefficient is a fixed nonzero integer multiple of α. Lower coefficients may vary arbitrarily with the stage. Weyl cancellation with fixed irrational leading coefficient is uniform in all lower coefficients. A direct induction applies van der Corput differencing with each fixed positive gap: the new leading coefficient is the old one times the degree and that gap. Take the limsup for each of finitely many gaps, then let the number of gaps tend to infinity. The degree-one case is the geometric sum. Weyl's criterion now gives the claim. The classical polynomial equidistribution proof is also presented in [these EPFL lecture notes](https://www.epfl.ch/labs/pde/wp-content/uploads/2020/03/Lecture2.1.pdf).

Fix β and put u_i={α z_i(t)+β}. The signed sum of the integers has discrepancy d, and the signs have zero total. Thus equal rounded h-sums occur precisely when

    0 ≤ Σ_(i<2h) r_i u_i−αd < 1.

In that case the expression inside the interval is the fractional part at the last site. Let E⊂[0,1) be any Jordan-measurable mask, using literal inclusion of each site's fractional part for retention. With f=1_E^{*h} on ℝ, the limiting proportion of designated blocks giving a rounded collision with ALL sites retained is

    ∫_ℝ f(s)f(s−αd) ds.

Indeed the first 2h−1 u_i have the Haar law, and membership of their signed sum minus αd in E accounts for the last site and the preceding carry condition together. All boundaries are null; the preimage of the boundary of E under the last nonzero linear form is null by Fubini. Convergence holds for every E and every intercept on the same single tester. For E=[0,1) and 0≤αd<h the integral is positive: choose the h positive coordinates near (1+αd/h)/2 and the h negative coordinates near (1−αd/h)/2. For h−1≤αd<h the integral equals (h−αd)^(2h−1)/(2h−1)! by the volume of the simplex of deficits from the 2h extremal coordinates. Endpoints of fractional parts have zero contribution in this Haar calculation.

## Mask size and cubic-price cost

When |E|>α/h, the set S={s:f(s)>0} has length at least h|E|>α. To check this here without any inverse sumset theorem, E contains its open interior U up to a null set. The density f is positive throughout hU. For any a<b in U, take h disjoint translates of U∩(a,b) by (h−1−j)a+jb, 0≤j<h. They lie in hU and in adjacent disjoint intervals. Exhausting U between a and b gives the asserted measure. Periodizing 1_S modulo α now gives overlapping translates of positive measure, so ∫f(s)f(s−αd)ds>0 at some positive integer d. The corresponding actual integer stages therefore defeat this phase mask.

Conversely, a half-open interval of length min(1,α/h) permits no nonzero multiple αd as a difference of two retained h-sums of fractional parts. Under phase equidistribution a retained fraction θ scales a degree-h rank price by α/θ^h. For universal Jordan-mask preservation we need θ≤min(1,α/h) at irrational slopes, hence the best possible factor is h, attained in the limit as α approaches h. For h=3 this gives factor three. Arbitrary modifications on a null set may change the mask on every actual site of a fixed row; this is why the simultaneous tester is formulated for Jordan-measurable masks.

## Unsafe rational slopes and all intercepts on the same row

For each reduced p/q with p≤h(q−1), prescribe residues for an additional block of 2h new sites with signed old sum 1. For a given intercept, the possible fractional parts have the form γ+k/q for 0≤k<q with a common 0≤γ<1/q. Take all negative indices k=0 and choose the h positive indices in {0,…,q−1} with sum p. Because p and q are coprime, each desired index determines a site residue modulo q. The signed residue sum of the sites is 1 modulo q, since the signed index sum equals p and any common rotation of the residue indices disappears from the signed sum modulo q.

Use a one-block tag as above with T divisible by q. For the first 2h−1 residual P_i choose arbitrary representatives of the prescribed site residues, then assign the last residual by the signed discrepancy-one formula. The congruence calculation puts that last site in its prescribed class. The rounded sums now coincide exactly. The relation between residue classes and the ordered fractional-part indices has only q distinct rotations as β varies, including the one-sided endpoint values. Add a fresh such block for each rotation and each unsafe rational, repeating them arbitrarily late. The old prefix remains intact by the same tag proof. This interleaving leaves the designated irrational stages unchanged.

## Exact finite masks at a rational slope

For a reduced slope p/q and a fixed intercept, label the possible fractional parts as γ+k/q for 0≤k<q. Fix an arbitrary allowed set K of these integer indices. The floor map preserves every retained B_h row if and only if

    (hK−hK) ∩ pℤ ⊆ {0}.

The safe implication follows from the exact sum of residues. Conversely, suppose the difference of two h-sums of allowed indices is pd≠0; exchange the two sides if necessary to make d positive. Choose corresponding residues for the old sites. Their signed residue sum is d modulo q by invertibility of p. Use the same 2h-site tag with last residual chosen to put the signed old sum at d, taking T divisible by q. The old set is B_h and all its designated sites survive; the rounded h-sums collide. The rational stages of the universal tester can enumerate ALL allowed index vectors and rotations, instead of only the full mask. Thus a single row tests all finite masks as well.

In particular reduction modulo p must be injective on the integer sumset hK. If K is nonempty with k elements then |hK|≥h(k−1)+1. To see this, successively replace h copies of min K with max K, sweeping one coordinate in order through K at each replacement. This gives a strictly increasing chain with h(k−1)+1 sites. Consequently the maximum cardinality of a universally safe mask is exactly min(q,ceil(p/h)). It is attained by a block of this length, whose h-sum diameter is at most p−1. Taking the full q residues recovers the strict threshold p>h(q−1). At a fixed p/q, the output modulo p depends only on the old residue modulo q. If p>1, a universally safe mask therefore misses at least p−ceil(p/h) classes modulo p, so it cannot give uniform counts at all moduli on any row. For B₃ the least universal nonintegral safe slope is 7/3. When q≥3 the integer bound p≥3q−2 implies 3p≥7q. When q=2 coprimality and safety require p≥5. The ratio 7/3 meets the criterion.

The irrational-stage and general all-order constructions are paper proofs. The exact rational B₃ equivalence and a six-site counterexample at every failing reduced slope are separately checked by Lean 4.33.1 in SharpRationalB3Iff.lean. The universal tester does not settle the origin problem about a bounded cubic enumeration of a B₃ set.
