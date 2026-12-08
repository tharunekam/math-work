# Sparse composite divisor labels with arbitrary phases

2026-12-08. Written extension of SparsePrimeLabelsArbitraryPhases.md (c875129acb27859fa13aaac66e6c0ffe7f574d9f); not Lean or catalog acceptance. No historical priority assertion.

## Theorem

Fix 0<a<1/3 and positive constants c,C. In a direction band X/2<d<=X, let Q be R nonempty, pairwise coprime integer labels in [P,2P], with c X^a<=P<=C X^a. A direction is allowed if divisible by at least one label. Starts are arbitrary integers and need not agree modulo any label. For each epsilon>0, a sufficient common length for SDR is

    O_epsilon(X^epsilon max(R, (X/P)^(1/3),
                              X^(1/3) R^(2/3)/P^(1/2),
                              (X R^2/P)^(2/7))).                 (1)

Thus for 0<a<1/4, 0<=gamma<a/2 and R=O(X^gamma), the sufficient exponent is

    theta=max((1-a)/3,(1+2gamma-3a/2)/3),

strictly smaller than (1+gamma-a)/3 for 0<gamma<a/2. The third term in the earlier prime-label theorem is redundant in this parameter range, because the first term exceeds P by a fixed power. The assertion includes square and composite labels whose prime factors are much smaller than P; no prime factor of a row must itself belong to [P,2P]. Example: labels are distinct prime squares of size X^(1/5), R<=X^(3/40). The exponent is 17/60, versus the generic sparse-family exponent 7/24. Corresponding common-window interval exponents are 77/60 and 31/24.

More generally, color the prime-overlap graph of arbitrary distinct labels in [P,2P] (edge if gcd>1) with chi colors and class sizes R_i. A sufficient common length is a constant times X^epsilon times the sum of (1) over classes. For 0<a<1/4, this is at most

    O_epsilon(X^epsilon [chi (X/P)^(1/3)
                + chi^(1/3) X^(1/3) R^(2/3)/P^(1/2)]).         (2)

In particular if each prime divides at most X^beta labels, greedy coloring gives chi=O(X^beta log X); the sufficient exponent is max(beta+(1-a)/3,(1+beta+2gamma-3a/2)/3). Compared to the generic sparse-family bound this is strictly better when beta<gamma/3 and beta+gamma<a/2. All exponent statements allow arbitrary positive slack. The case of subpower prime repetition retains the pairwise-coprime exponent. The same conclusions hold for arbitrary cyclic phases at modulus >X(X-1), via the established empty-gap lift.

## 1. Local rich-label exclusion

Use a common window of XL slots and a deficient family of m distinct directions, each with L consecutive sites (take L even). Write M=X sum_{q in Q}1/q, so m<=M and M is comparable to XR/P. The unmarked local midpoint estimate gives L^3 << X^epsilon m and the absolute bound L<<X^(1/3). These are the previously proved UniformFourThirds.md estimates. All uses of X^epsilon below mean any fixed positive exponent, with its own constant; at the end choose the individual losses sufficiently small.

For each q let G_q be all rows with q|d (not only those designated q). Each row belongs to at most J=O_a(1) such groups: the product of its pairwise coprime labels divides d<=X, each label is >=P. Partition G_q by phase mod q and divide all sites in a phase by q after subtracting its representative. Directions remain distinct in (X/(2q),X/q], the span is O((X/q)L), and each class has at most X/q rows.

The density lemma of SparsePrimeLabelsArbitraryPhases.md section 1 applies to these rescaled integer rows; it does not require a prime scale. For any fixed delta,lambda>0, if a proportion delta of incidences of m' rows have degree >=lambda L then L^3 << X^epsilon m'. Consequently, if L>>X^epsilon (X/P)^(1/3), fewer than delta m_q L incidences in G_q occur at sites with G_q degree >=lambda L. Sum over q using the bounded membership J. This is the same Varnavides/midpoint argument as the prime-label manuscript, with the exact group-size bound justified above.

Designate one label q(d) per row. Let H=L/K for a sufficiently large fixed constant K and let V be the sites of degree >=H. Set lambda=1/(2K) and choose delta sufficiently small in terms of J. At every high site at least half the incidences lie in designated-label classes of size >=degree/(2R). Requiring both the second endpoint w and midpoint x=(u+w)/2 of a same-parity middle-row pair to be in V and to have G_q degree <H/2 costs only a small fixed fraction of all m L^2 triples, by the degree and rich-incidence estimates. Trim true original pair multiplicity as in UniformFourThirds.md. For L>>R, choosing a different left row of the same designated label yields >>mL^3/R paths. Their output (d,x,w) has O(A) preimages, A=mean sigma_-1(d)<<X^epsilon, recovering u=2x-w. For q put V_q={v in V:deg_Gq(v)<H/2}. At least H/2 incident rows at each site of V_q have slopes not divisible by q.

For the actual phase a_d of a row d, define E_q as the sum over designated d of the squares of the residue-class counts of V_q modulo d, restricted to residues b=a_d mod q. The map b -> 2b-a_d preserves this restriction and has at most two preimages (also for composite q). Residue Cauchy-Schwarz gives

    m L^3/R << A sum_q E_q.                                    (3)

This is the marked-path argument of the prime-label proof; the only new analytic work is the composite-label diagonal and slope estimate.

## 2. Composite-label diagonal: partial gcds must be counted

A row of slope e not divisible by q need not have gcd(e,q)=1. For a fixed phase mod q it hits at most 1+L gcd(e,q)/q sites. Enlarge the set of possible such slopes to the union of multiples of labels r != q. Since gcd(r,q)=1,

    sum_{j<=X/r} gcd(rj,q)
       = sum_{g|q} phi(g) floor(X/(rg))
       <= (X/r) tau(q).

The first equality is the standard gcd divisor identity and uses coprimality. Over all r the total is <=M tau(q); the number of slopes is <=M. By H/2 endpoint averaging, the number of sites of V_q in any fixed phase is << X^epsilon M(1/q+1/L). Multiplying by the number of rows designated q and summing bounds the entire diagonal by <<X^epsilon M^2(1/P+1/L). In particular the prime-only shortcut gcd(e,q)=1 is not used.

## 3. Fourier slope average, including all partial divisors

For distinct endpoints use the exact complementary quotient decomposition of the prime-label proof: t=|v-u|/d is in [1,2L] up to an absolute span constant; sign and t determine d. A row pair contributes O(1+L/t) boxes of side lengths O(t). The outer direction is divisible by q, hence the rectangle congruence is modulo tq. Its offset and interval starts may depend on both slopes. We majorize each Fourier interval sum in absolute value, uniformly over all such starts and lengths.

For an order l|tq and a unit frequency v modulo l, set g=gcd(r,l). Slopes e=r j, j<=X/r, give

    sum_j |sum_{i in interval} exp(2 pi i v rji/l)|
        << (X/r)(t g/l + log(2l)).                            (4)

Indeed j residues modulo l/g occur O(Xg/(rl)) times, using r l<=8P^2 L << X because 2a+1/3<1; the zero residue contributes O(t), other residues have the harmonic reciprocal-distance bound. This is exactly the elementary argument used for prime labels, with g any divisor. Since r!=q is coprime to q, gcd(r,l)=gcd(r,gcd(l,t)) divides t. Also at most omega(l) labels have gcd(r,l)>1, because the labels are pairwise coprime. Consequently the summed slope majorant is

    M(t/l+log(2l)) + (X t/l) sum_{r!=q:gcd(r,l)>1} gcd(r,l)/r.

Square it using Cauchy-Schwarz over the at most omega(l) exceptional labels and character orthogonality modulo tq. Absorb logarithms and fixed divisor powers into X^epsilon. The ordinary part is << X^epsilon M^2(t/q+1). The exceptional part is at most

    X^epsilon (X^2 t/q) sum_{r!=q} r^(-2)
                   sum_{g|r, g|t, g>1} g.                     (5)

For verification, after the 1/(tq) Fourier normalization, the exceptional divisor weight is sum_{l|tq, gcd(r,l)>1} phi(l) gcd(r,l)^2/l^2. Put g=gcd(r,l). Since g|l, each summand is <=g, and g|t by coprimality. Group by g and bound its multiplicity by tau(tq). This gives (5), without assuming squarefree labels or using a prime-only exceptional term.

Now sum over t and the O(1+L/t) boxes. For every g<=2L,

    sum_{t<=2L:g|t}(1+L/t)t << L^2/g.

For larger g the sum is zero. The g factor in (5) cancels exactly. Averaging the endpoint slopes by dividing by (H/2)^2 gives

    offdiag(E_q) << X^epsilon [M^2(1/q+1/L)
                  + (X^2/q) sum_{r!=q} tau(r)/r^2]
                << X^epsilon M^2(1/P+1/L).

The last inequality uses M>=XR/(2P), R>=1, and the uniform divisor estimate. The sign and t recover each actual outer direction, so enlarging to all q-divisible directions and ignoring its phase is an upper bound. Independently variable rectangle offsets are harmless because (4) is uniform.

Combine with the diagonal and sum over q. Equations (3) and the unmarked L^3 << X^epsilon m imply

    L^6 << X^epsilon R^2 M^2(1/P+1/L).

One of the two summands dominates, giving the last two terms of (1). Include the exclusions L>>R and L>>X^epsilon(X/P)^(1/3). This proves (1) locally by Hall's theorem. For a<1/4, R<=P+1 is dominated by (X/P)^(1/3), and L above that threshold exceeds P, so only the first and third terms of (1) are needed.

## 4. Arbitrary placements and overlapping labels

The sliding-window argument of MediumCompositeDivisorLabels.md section 4 transfers each local sufficient length ell to independent length k>=2ell: in windows of X ell consecutive slots, each row of step in (X/2,X] is eligible in at least kX/4 windows, and each original site occurs in exactly X ell windows. Apply Hall matching to eligible rows in each window. Summing gives |union| >= k m/(4ell). This holds for every row subfamily, with the same sufficient ell. Taking k>4ell proves independent matching.

For overlapping labels choose a proper coloring and designate each row to one of its labels. Apply the preceding density bound to each color's subfamily, all on the original site union of size s. If k>=2 max ell_i, then m_i<=4s ell_i/k. Summing over colors, k>4 sum ell_i excludes Hall deficiency. When a<1/4, sum R_i^(2/3)<=chi^(1/3)R^(2/3), proving (2). If each prime divides at most B labels, a label q has at most (B-1)omega(q) neighbors, hence chi<=1+(B-1)log_2(2P). No common-factor size restriction is required within the full family because each color is coprime. For dyadic bands apply the same density summation, with the usual geometric sums for polynomial exponents, or disjoint interval blocks for the original matching problem.

## Scope

This is a restricted-class polynomial improvement and extends arbitrary-phase slope exclusion from sparse prime labels to composite divisors and sparse prime-overlap graphs. The unrestricted prime/rough families remain open. The proof inherits the earlier written midpoint and Varnavides arguments, not a native Lean verdict. The accompanying exact integer checker tests the new partial-gcd identities, diagonal bounds, harmonic residue multiplicities, divisor-weight cancellation, overlap coloring, and finite arbitrary-phase marked-path decoding. It is not a proof of the analytic estimates or historical novelty.
