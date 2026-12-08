# Sparse prime labels: a polynomial gain beyond direction sparsity with arbitrary phases

2026-12-08. Written mathematical deduction using Varnavides' theorem and earlier midpoint estimates. No Lean or stock acceptance. No historical novelty claim.

## Theorem

Fix 0<a<1/4, 0<=gamma<a/2, and fixed positive constants c,C. In a dyadic band X/2<d<=X, let P satisfy c X^a<=P<=C X^a, and choose a set Q of R<=C X^gamma distinct primes in [P,2P]. Every direction d is divisible by at least one member of Q. Starts are completely arbitrary integers (no phase restriction). One progression per distinct direction is chosen.

For every epsilon>0, a sufficient common length for independent integer matching is O(X^(theta+epsilon)), where

    theta=max((1-a)/3, (1+2gamma-3a/2)/3, (2+4gamma-2a)/7).

The same bound holds for arbitrary cyclic starts at modulus >X(X-1) (using the existing empty-gap lift). For a family across dyadic bands satisfying these hypotheses in each band, the corresponding independent matching length is O(n^(theta+epsilon)), and the interval width is O(n^(1+theta+epsilon)).

This is strictly better than the generic sparse-direction estimate X^((1+gamma-a)/3+epsilon) if 0<gamma<a/2. Indeed the three savings relative to that exponent are gamma/3, (a/2-gamma)/3, and (1-a-5gamma)/21, all positive because a<1/4. For example a=1/5, gamma=3/40 gives theta=17/60=0.28333..., versus the generic sparsity exponent 7/24=0.29166... . This is a restricted-class gain, not an unrestricted polynomial improvement. Large prime directions remain untreated.

## 1. Rich incidences cannot concentrate on one prime label

We use UniformFourThirds.md sections 2--5 (immutable earlier manuscript f0e0b7f845c8ac9f6a5477f10f12046a908910ab). Its actual pair-multiplicity bound, midpoint injection and energy bound remain valid if the common span is at most a fixed constant times YL for directions Y/2<d<=Y: the complementary quotient cutoff and constants merely change by that factor.

A useful density version: fix delta,lambda>0. For m nonempty arbitrary-phase rows of length L in this band and span, let V be the sites having degree at least lambda L. If >=delta mL incidences lie in V, then for every eta>0,

    L^3 <<_(delta,lambda,eta) Y^eta m.                          (1)

For small L the conclusion is immediate. At least delta m/2 rows have >=delta L/2 sites in V (the other rows contribute at most delta mL/2). Varnavides' theorem (the positive-density three-term AP consequence of Roth; e.g. https://ecroot.math.gatech.edu/long3.pdf, Theorem 2, dropping the O(L) trivial triples) gives c_delta mL^2 ordered distinct endpoint triples (e,u,w) whose midpoint x and both endpoints lie in V. The earlier actual multiplicity second moment is O(mL^2 A) with A=mean sigma_-1(d); trimming pairs of multiplicity >C_delta A leaves a fixed positive fraction. Choose another row through u in >=lambda L-1 ways, and map the path to (d,x,w). Recover u=2x-w; the fibre has at most C_delta A middle rows. Residue Cauchy--Schwarz bounds the output count by sqrt(2) times E(V)=sum_d sum_b m_d(b)^2. Since |V|<=m/lambda by counting incidences, the diagonal is <=m^2/lambda. The off-diagonal bound of UniformFourThirds, averaging both endpoint rows with degree threshold lambda L, gives O_lambda(sum_{e,f} B(e,f)), where B(e,f)<=sigma_-1(e) tau(gcd(e,f)). The elementary divisor estimate absorbs A and B into Y^eta (choose the individual losses sufficiently small), proving (1).

Now in the original band fix a common window of XL slots and a hypothetical deficient family of m distinct rows of even length L. Its union U has |U|<=m. Choose one designated prime q(d) in Q dividing each d. Let G_q be all actual rows whose directions are divisible by q, with m_q members, not merely the rows marked q. For a fixed q, partition G_q by start residue modulo q and divide by q in each class. The new directions are distinct in (floor(X/q)/2,floor(X/q)], and the span is O((X/q)L). At a site, G_q-degree comes from exactly one residue class. By (1), whenever

    L > C_(delta,lambda,eta) X^eta (X/P)^(1/3),                (2)

fewer than delta m_q L incidences in G_q lie at sites of G_q-degree >=lambda L. This follows class by class from the contrapositive of (1), since each class contains at most X/q rows; sum the bounds over classes. The sum of m_q over Q is at most J_a m, for a constant J_a, because a direction <=X has at most log X/log P distinct prime factors >=P. Hence fewer than delta J_a mL marked-row incidences lie at a site rich in their own G_q. This holds for any phases.

## 2. Marked paths with endpoints outside the exceptional slope group

Take K sufficiently large absolute, H=L/K, and V={z:deg(z)>=H}. Fewer than mL/K incidences are at low sites. Set lambda=1/(2K); take delta small enough relative to J_a. Assume (2). At any high site u, split incident rows by their designated q (at most R groups). At most half the incidences there belong to groups of size <deg(u)/(2R). Among all mL incidences a positive proportion therefore have a group of size at least H/(2R). Consider same-parity endpoint triples (e,u,w) from those incidences; there are >>mL^2. Requiring x=(u+w)/2,w in V loses O(mL^2/K). Requiring that x,w are not rich in G_{q(e)} loses at most 2 delta J_a mL^2: fixing one role and one remaining index determines the third. Choose K and delta so these losses are small. Trim actual pair multiplicity as in UniformFourThirds with a sufficiently large constant times A. Assuming L>>R, each retained triple has >>L/R choices of a distinct left row d through u with q(d)=q(e). This yields >>mL^3/R labelled paths.

For each q set V_q={z in V:deg_{G_q}(z)<H/2}. Both endpoints x,w of a marked path belong to V_q, and at least H/2 actual rows through each have slope not divisible by q. They also both equal the left row's start a_d modulo q, since the middle row has step divisible by q. For each d marked q put m_d(b)=#{v in V_q:v=b mod d} and

    E_q^* = sum_{d: q(d)=q} sum_{b mod d, b=a_d mod q} m_d(b)^2.

As before, (d,x,w) determines u and has O(A) middle rows, and the map b->2b-a_d preserves the phase class modulo q with at most two preimages. Cauchy--Schwarz gives

    mL^3/R << A sum_q E_q^*.                                  (3)

Importantly, we keep only the actual phase of each left row for the diagonal; no assumption about how many phases occur is made.

The diagonal of E_q^* is <= C m m_q^mark / q. Indeed every z in V_q in one specified phase has >=H/2 incident slopes NOT divisible by q, and each such row hits that phase at most 1+L/q times. Here and below we may either assume L>=P, giving O(m/q), or keep O(m(1/q+1/L)) if L<P. In general the diagonal sum over q is O(m^2(1/P+1/L)). The off-diagonal may now be enlarged to all d in the band divisible by q and all ordered endpoint pairs in V_q, irrespective of phase.

## 3. Slope average excluding q

Write S=sum_{p in Q}1/p, M=XS, so m<=M and M is comparable to XR/P. Assume the nonempty Q case. The earlier absolute unmarked local theorem bounds L=O(X^(1/3)) in a deficient family. For large X, all p,q<=2P satisfy p(2L)q<=X since a<1/4. (The weaker condition a<1/3 would suffice here.) Let E^{(q)} consist of integers e<=X divisible by some p in Q other than q, excluding q-divisible integers. Every actual endpoint slope not divisible by q belongs to E^{(q)}.

For a difference v-u with an outer divisor d divisible by q, put t=|v-u|/d, so 1<=t<=2L, and fix the sign. The complementary-quotient strip and rectangle decomposition of MediumCompositeDivisorLabels.md gives at most 1+L/t boxes of both index lengths O(t) per pair of actual slopes e,f. The condition tq|v-u is a congruence in two indices modulo tq. Its phase may depend arbitrarily on e,f and the box. We upper bound the magnitude of each character sum independently of starts and box positions before summing slopes.

For an order l|tq, the interval exponential sum of length <=C t along e is bounded by min(Ct,1/(2||ve/l||)), where v is a unit modulo l and the value at zero is Ct. Summing over e=p j, j<=X/p, each residue of j modulo l/gcd(p,l) occurs O(X gcd(p,l)/(p l)) times, by p l<=X. Summing the elementary harmonic bound in these residues yields

    sum_{e=p j<=X} |interval sum| << (X/p)(t gcd(p,l)/l + log(2l)).

This also bounds arbitrary interval starts and lengths <=Ct. Enlarge E^{(q)} to the union over p!=q (overlaps may be counted repeatedly). Let g(l) be the number of these p dividing l. We obtain

    sum_{e in E^{(q)}} |interval sum|
       << M(t/l+log(2l)) + X (t/l) g(l).

For both slope coordinates the same bound applies; squaring and using (a+b)^2<=2a^2+2b^2, then character orthogonality, bounds the summed rectangle count by

    << X^eta [ M^2 (t/q + 1)
             + X^2 (t/q) sum_{p in Q, p!=q, p|t} 1/p ].        (4)

Details: the ordinary main term uses sum_{l|tq} phi(l)/l^2<=tau(tq), and the logarithmic error uses sum_{l|tq} phi(l)=tq. For the exceptional term g(l)<=J_a since l<=X. Thus sum_{l|tq} phi(l)g(l)^2/l^2 <= J_a sum_{p!=q,p|t} sum_{l|tq,p|l}1/l <= J_a tau(tq) sum_{p!=q,p|t}1/p. This last step is where excluding the q-slopes is essential. The congruence can have arbitrary offsets: all bounds are on absolute character magnitudes. The possible index boxes depend on both slopes but have a uniform majorant for each slope, hence the separate slope sums are legitimate. All logarithms and divisor factors are absorbed in X^eta.

Sum (4) over the boxes, signs and t<=2L, and divide by (H/2)^2 to average actual endpoint rows at each good site. For each p,

    sum_{t<=2L,p|t} (1+L/t)t <= O(L^2/p).

Consequently the off-diagonal of E_q^* is

    << X^eta [ M^2(1/q+1/L)
             + (X^2/q) sum_{p in Q,p!=q} 1/p^2 ]
    << X^eta M^2(1/P+1/L).

In the last inequality sum_p 1/p^2 <= R/P^2 and M>=XR/(2P), R>=1. In the main error term sum_t(1+L/t)=O(L log(2L)); absorb the logarithm. The unique sign and quotient t recover each outer direction d, and every pair of actual endpoint rows is counted. The diagonal from Section 2 is at most M^2(1/P+1/L) after summing, so

    sum_q E_q^* << X^eta R M^2(1/P+1/L).                       (5)

## 4. Eliminate m and transfer to independent placements

The unmarked local argument gives L^3 << X^eta m. Equations (3),(5) and A<<X^eta give m L^3 << X^eta R^2 M^2(1/P+1/L). Multiplying the inequalities and relabeling arbitrary subpower losses yields

    L^6 << X^eta R^2 M^2(1/P+1/L).

Therefore, including the exclusions (2), L>>R and bounded L,

    L <<_epsilon X^epsilon max( R, (X/P)^(1/3),
                                (R M/sqrt(P))^(1/3), (RM)^(2/7) ).

Since gamma<a/2 and a<1/4, the R term is dominated by (X/P)^(1/3). Substitute M<=XR/P to get the claimed theta. This establishes the local sufficient length by Hall's theorem. The phase-free slope exclusion is the extra gain over merely counting the <=XR/P possible directions.

For independent placements use the exact sliding-window argument in MediumCompositeDivisorLabels.md section 4. If ell is a local sufficient length and k>=2ell, a row of step e in (X/2,X] is eligible in at least kX/4 windows of XL slots with L=ell. Match eligible rows in each window; each original site occurs in exactly Xell windows. Thus the union of any subfamily has size >= k m_X/(4ell). Sum over bands to rule out Hall deficiency for k>=4 sum ell_X. The cyclic claim follows by FiniteModulus.md with b=1, cutting a gap >max direction in any deficient union with <=X-1 sites. For small X enlarge constants. No checker acceptance is implied by this written proof.

## Scope

Sparse prime labels are a genuinely restricted envelope. A general period may lack a prime factor in the required band, and even those with medium primes may require a dense label set. The result does not cover pure large-prime periods. The analytic step uses the classical density theorem; exact finite tests cannot certify that theorem or the asymptotic proof. The next obstacle is extending slope exclusion to dense mark sets or controlling large-prime residual periods.
