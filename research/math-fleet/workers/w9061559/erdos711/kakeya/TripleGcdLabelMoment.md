# Triple-gcd moment for overlapping divisor labels with arbitrary phases

2026-12-08. Written deduction from the existing local midpoint and Varnavides estimates; no Lean or catalog acceptance. No historical novelty claim. The unrestricted root remains open.

## Theorem

Fix 0<a<1/3, P comparable to X^a, and let Q be any R distinct integers in [P,2P]. Choose distinct directions X/2<d<=X, each divisible by at least one q in Q. The starting integers are completely arbitrary. Define

    A(Q) = R^(-3) sum_{q in Q} sum_{r,s in Q\{q}} gcd(q,r,s)
         = R^(-3) sum_{g>=1} phi(g) N_g (N_g-1)^2,

where N_g=#{q in Q:g|q}, and r=s is allowed. (The identity is the usual divisor expansion of gcd.) A sufficient common length for distinct representatives is

    O_epsilon(X^epsilon max{ R, (X/P)^(1/3),
                X^(1/3) R^(2/3) A(Q)^(1/6)/P^(1/2),
                (X R^2/P)^(2/7) }).                              (1)

The R=1 case is covered by rescaling phase classes by the sole label. No coprimality, overlap-graph coloring, bound on the number of labels dividing a direction, or common residue condition is assumed.

For 0<a<1/4, R=O(X^gamma), A(Q)=O(X^beta), the sufficient exponent is

    theta=max((1-a)/3, (1+2gamma-3a/2+beta/2)/3).

If gamma>0 and 2gamma+beta<a, this is strictly better than the generic sparse-direction exponent (1+gamma-a)/3. The same independent-placement theorem transfers to cyclic families at modulus >X(X-1), and to matching all such bands in an interval of width O_epsilon(n^(1+theta+epsilon)).

### A new dense-overlap example

If Q consists of R consecutive labels in [P,2P], or has R labels contained in an interval of length O(R), then A(Q)=O(1). Indeed N_g>=2 forces g<=C R by taking a difference of labels; for such g, N_g<=1+C R/g<=2 C' R/g. Thus the divisor sum is O(R^3 sum_{g>=1}1/g^2). In a consecutive interval the even labels alone form a clique of size floor(R/2) in the prime-overlap graph. This case is not captured by the previous subpower-coloring guarantee. For a=1/5 and R comparable to X^(3/40), all integer labels in such a short interval, not merely coprime labels, give row exponent 17/60 and interval exponent 77/60, versus the generic sparse exponent 7/24 and width 31/24.

## 1. Marked groups, not all divisibility groups

Work first in a common window of XL slots, with a hypothetical deficient family of m rows of even length L. Put M=X sum_{q in Q}1/q, so m<=M and M comparable to XR/P. The earlier UniformFourThirds.md local unmarked estimate gives L^3 <<_eta X^eta m and the absolute bound L<<X^(1/3). We use arbitrary positive exponent losses eta, choosing them small at the end.

Designate exactly one label q(d)|d per row. Let G_q be ONLY the rows designated q, not all rows divisible by q. This change is important: these groups partition the rows even for strongly overlapping labels. In each phase mod q divide the sites by q after subtracting the phase. The rescaled directions are distinct in (X/(2q),X/q] with span O((X/q)L), and there are at most X/q of them. The rich-incidence estimate in SparsePrimeLabelsArbitraryPhases.md section 1 (Varnavides and the earlier actual-fibre midpoint argument) implies that, for any fixed delta,lambda>0, if L >> X^eta (X/P)^(1/3), fewer than delta m_q L incidences in G_q occur at sites of G_q-degree >=lambda L. Sum over q: the loss is at most delta mL, with NO label multiplicity factor. The rescaling works regardless of any further factors of the designated directions.

Let H=L/K with sufficiently large fixed K, and V the sites of total degree >=H. Define V_q={z in V:deg_Gq(z)<H/2}. Fewer than mL/K incidences lie outside V. At a high site, at least half its incidences belong to marked groups of size >=its degree/(2R). As in the earlier marked-path proof, choose a same-parity endpoint pair (u,w) in the middle row e whose incidence at u belongs to such a large group. Require x=(u+w)/2 and w to be in V_q, q=q(e). The discarded triples are O(mL^2/K+delta mL^2): for any one role a bad incidence has at most O(L) choices for the other index. Trim actual pair multiplicity by a large constant times the mean A_0 of sigma_{-1}(d), using UniformFourThirds.md. If L>>R, retain >>mL^3/R labelled paths by taking a different left row d of the same designation q through u. Their output (d,x,w) has O(A_0) preimages since u=2x-w determines the actual pair; A_0<<X^eta. Both output sites equal the left row's phase a_d modulo q.

For each marked q put m_d(b)=#{z in V_q:z=b mod d}, and define

    E_q=sum_{d designated q} sum_{b mod d: b=a_d mod q} m_d(b)^2.

The residue map b->2b-a_d preserves the phase class and has at most two preimages. Cauchy-Schwarz in the residue counts, just as in the previous marked-path proof, gives

    m L^3/R << A_0 sum_q E_q.                                  (2)

At every site of V_q there are >=H/2 actual endpoint rows designated some r!=q. They need NOT have direction coprime to q, or even direction not divisible by q. The remaining argument keeps all their partial and full gcds. Overcounting them by the slope envelopes r*j<=X for r!=q is valid because every actual row has exactly one designation and the envelope contains that direction.

## 2. Diagonal

For a fixed phase modulo q, a row of step e has at most 1+L gcd(e,q)/q sites in it. For any label r,

    sum_{j<=X/r} gcd(rj,q)
      = sum_{g|q} phi(g) floor(X gcd(g,r)/(rg))
      <= (X/r) tau(q) gcd(r,q).

The equality follows by writing g|rj iff g/gcd(g,r)|j. Therefore the phase size in V_q is at most

    << X^eta [ M/L + (X/q) sum_{r!=q} gcd(q,r)/r ]

by dividing incidence counts by H/2. Multiply by the number m_q of rows designated q. Since m_q<=X/q and r/q<=2, the second contribution is at most

    << X^eta (X^2/q) sum_{r!=q} gcd(q,r)/r^2.

This is already contained in the r=s terms of the triple-gcd expression used below. The total first contribution is O(X^eta M^2/L).

## 3. Cross-label cancellation in the slope energy

Use the complementary-quotient rectangle decomposition from MediumCompositeDivisorLabels.md and the sparse label manuscripts. An endpoint pair v!=u and outer direction d gives t=|v-u|/d<=2L (a fixed constant multiple would be harmless). For a fixed sign and t, each actual endpoint row pair contributes O(1+L/t) boxes of index lengths O(t). Since q|d, the required congruence is modulo tq. The offset and the box starts may depend arbitrarily on both endpoint rows. For an order l|tq, the absolute character-sum majorant for slopes e=rj<=X is

    << (X/r)(t gcd(r,l)/l + log(2l)).

This is the elementary harmonic-residue bound: the j residues modulo l/gcd(r,l) have multiplicity O(X gcd(r,l)/(rl)) since rl<=O(P^2 L)<<X (a<1/3). Sum the interval exponential-sum bound min(Ct,1/(2||ve/l||)) over those residues, with the value Ct at zero. The bound is uniform over any choice of the index interval of length O(t). Thus absolute character magnitudes can be averaged independently over both slope coordinates even when offsets depend on both.

Summing over labels r!=q, squaring via (a+b)^2<=2a^2+2b^2, and using character orthogonality, bounds the total rectangle count by

    << X^eta [ M^2 + (X^2 t/q) sum_{l|tq} phi(l)/l^2
                        (sum_{r!=q} gcd(r,l)/r)^2 ].             (3)

For the logarithmic term use sum_{l|tq} phi(l)=tq; divisor powers and logs may be absorbed into X^eta. Crucially, expand the square, rather than bounding the number of labels meeting the order l.

For fixed r,s!=q expand both gcds:

    gcd(r,l) gcd(s,l)
      = sum_{g|r, h|s, lcm(g,h)|l} phi(g) phi(h).

Let v=lcm(g,h). In (3) the inner sum over l|tq with v|l is zero unless v|tq, and otherwise <=tau(tq)/v. Set b=v/gcd(v,q); the condition v|tq is exactly b|t. The quotient weight satisfies the exact inequality

    sum_{1<=t<=2L, b|t} (1+L/t)t <= 6 L^2/b.

After summing boxes and quotients, dividing by (H/2)^2 to average both actual endpoint rows, and absorbing the divisor counts, the contribution of (g,h) to the r,s term is proportional to

    phi(g) phi(h) gcd(v,q)/v^2 <= gcd(g,h,q).                    (4)

To prove (4), replace phi(g)phi(h) by gh. For a prime with valuations i>=j in g,h and c in q, the left side has valuation j-i+min(i,c), which is at most min(j,c), the valuation of gcd(g,h,q). The resulting inequality holds prime by prime (the left side can have negative valuation), and hence as a rational divisibility inequality. Finally gcd(g,h,q)<=gcd(r,s,q), and there are tau(r)tau(s) terms. The new triple-gcd cancellation is exactly the gain over the previous coloring argument. No exceptional-order disjointness is needed.

The logarithmic term of (3), after summing t and boxes, is O(X^eta M^2/L). The sign and t recover the outer d uniquely from the actual endpoint difference. Counting all q-divisible outer directions, dropping their phase restriction off the diagonal, and all endpoint envelopes is an upper bound. Hence

    offdiag(E_q) <<_eta X^eta [ M^2/L +
             (X^2/q) sum_{r,s!=q} gcd(q,r,s)/(rs) ].

Combining the diagonal from section 2 and summing over q gives

    sum_q E_q <<_eta X^eta [ R M^2/L + X^2 R^3 A(Q)/P^3 ]
              <<_eta X^eta R M^2 (1/L + A(Q)/P).                (5)

All bounds are for actual rows and arbitrary phases; no averaging over starts.

## 4. Sufficiency and transfer

Combine (2),(5) and L^3<<X^eta m to obtain

    L^6 <<_eta X^eta R^2 M^2 (1/L + A(Q)/P).

If A(Q)=0 the first summand alone suffices; otherwise one of the two terms dominates, giving the last two energy thresholds in (1). Include the assumptions L>>R and L>>X^eta(X/P)^(1/3) and enlarge the constant for bounded X. Relabel eta so all losses fit the stated epsilon. The R=1 case can alternatively be handled by dividing each disjoint phase class by q and using the unmarked local estimate; no marked paths between different groups are needed. This proves local Hall sufficiency.

For a<1/4, R<=P+1 and (X/P)^(1/3) exceeds P by a fixed power. For R>=2, A(Q)>=((R-1)/R)^2>=1/4, so the 1/L term is dominated once L exceeds the rescaled threshold. This yields the simplified exponent. The same sliding-window argument from MediumCompositeDivisorLabels.md section 4 transfers local sufficiency ell to arbitrary placements at k>4ell: any length-k row of direction in (X/2,X] is eligible in at least kX/4 integer windows of Xell slots, and every site belongs to Xell such windows. Match eligible rows in each window and sum, yielding union size >=km/(4ell), for every subfamily. Dyadic summation gives the stated interval bound; the empty-gap lift gives the cyclic conclusion. Use the full label envelope and its moment for each subfamily (zero marked groups can still be retained as upper envelopes).

This proof inherits the earlier written local midpoint, Varnavides, and rectangle estimates. The new algebraic cancellation (4), diagonal identity, exact moment expansion and short-interval bound are elementary. Exact finite checks do not certify the inherited analytic proof or its asymptotic claims. The unrestricted large-prime and dense label families are not settled.
