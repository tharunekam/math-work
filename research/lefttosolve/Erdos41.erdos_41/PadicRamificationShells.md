# Ramified p-adic rank profiles: exact cube lifting and robust weighted shell obstruction

Written proof only. This extends ProfiniteCubicResidueProfiles.md (many primes, prime squares) to one fixed prime and arbitrary depth, including p=2,3, higher-degree locally analytic maps, and adversarial deletion of ranks. It also records and strengthens the previous uncommitted pure-cube single-prime argument. No unrestricted Erdős 41 proof is claimed.

## 1. Capacity and exact cube counts

For a finite ordinary integer B3 row A in [0,N] with m members, write pi_k for its probability law modulo p^k. Each ordinary integer triple sum has at most six ordered representations, so

    p^k pi_k^{*3}(z) <= 6 p^k (floor(3N/p^k)+1)/m^3
                       <= (18N+6p^k)/m^3.                  (1)

For a positive upper critical density c, take cutoffs with m>=c N^(1/3) and a subsequential profinite residue law pi. Every fixed k satisfies p^k pi_k^{*3}(z)<=18/c^3. This is an ordinary integer B3 argument, not a modular B3 assumption.

Let T_p(k) count ordered x,y,z modulo p^k with x^3+y^3+z^3=0, and let P_p(k) count the primitive solutions (at least one unit variable). Write C_p=P_p(1). For p!=3, a primitive solution modulo p has a unit partial derivative, so for every subsequent digit it has p^2 lifts. Thus P_p(l)=C_p p^(2l-2). In particular C_p>=3(p-1)>0 by choosing exactly one zero coordinate and opposite nonzero coordinates; C_p=p^2-1 when p=2 mod 3.

For p=3 and l>=2, every primitive solution has exactly two unit coordinates. Indeed the unit cubes modulo 9 are +/-1 and neither one nor three such signs can sum to zero modulo 9. The nonunit coordinate has 3^(l-1) choices, either chosen unit coordinate has 2*3^(l-1) choices, and the remaining cube target has exactly three unit cube roots. To see the last assertion, write a unit as +/- (1+3t); its cube is +/- [1+9(t+3t^2+3t^3)]. The map t->t+3t^2+3t^3 preserves p-adic distances, hence permutes every residue ring. There are exactly three lifts of each t modulo 3^(l-2) to modulo 3^(l-1). Multiplying by the three possible locations of the nonunit gives P_3(l)=2*3^(2l), whereas P_3(1)=8.

Define g_p(l)=P_p(l)/p^(2l), and gamma_p=inf_(l>=1) g_p(l). Thus gamma_p=C_p/p^2>0 for p!=3 and gamma_3=8/9. For R=ceil(k/3), exact decomposition by minimum variable valuation yields

    T_p(k)/p^(2k) = sum_(r=0)^(R-1) g_p(k-3r) + p^(k-3R).    (2)

In fact, at valuation r write the variables as p^r times a primitive tuple modulo p^(k-3r); the three variables have p^(6r) additional lifts modulo p^(k-r). The all-divisible tail contributes p^(3(k-R)) triples. In particular every prime has a linearly divergent normalized ternary peak. At p=3 the sum in (2) is exactly 2R-(10/9)*1_(k=1 mod 3). This establishes the formerly only qualitative p=3 case with exact constants.

## 2. A robust primitive-shell inequality

At modulus q=p^l, fix one coordinate of a primitive solution. At least one of the other two coordinates is a unit: exactly one unit among all three cannot satisfy the congruence mod p. In each of the two choices of a unit coordinate, there are at most q choices for the remaining coordinate and at most three roots for that unit cube target. For p!=3 the last bound follows from the at-most-three roots modulo p and unique lifting; for p=3 it follows from the explicit unit calculation above (also valid as a bound at l=1). Hence every coordinate degree in this ternary hypergraph is <=6q.

Let w:Z/qZ->[0,1] be arbitrary, with mean defect eps=1-q^(-1)sum w. The weighted primitive count satisfies

    sum_primitive w(x)w(y)w(z) >= q^2 max(0,g_p(l)-18 eps).    (3)

Indeed 1-w(x)w(y)w(z)<=sum of the three coordinate defects. Each of the three weighted defect sums is bounded by 6q * q eps. This permits completely correlated, adversarial selection of the retained residue ranks; no conditional independence of the selection or of different residue digits is used. Independent sampling of three draws is just the definition of convolution.

## 3. Local straightening and finite approximate ramification

Let F have a convergent p-adic Taylor expansion about a in Z_p,

    F(a+x)=c0+c1*x+c2*x^2+c3*x^3+...,

with all c_j in Z_p and c3=p^v u, u a unit. A polynomial is sufficient; an integral series converges on every ball p^s Z_p with s>=1. Put e=v_p(3) and choose any integer s>=v+2e+1. For a modulus p^k assume k<=v_p(c1)+s and k<=v_p(c2)+2s, using infinity for the valuation of zero. Thus the linear and quadratic terms vanish modulo p^k throughout a+p^s Z_p. For all t in Z_p we have

    F(a+p^s t) = c0 + p^(v+3s) u t^3 H(t) (mod p^k),
    H(t)=1+sum_(j>=4) (c_j/u) p^((j-3)s-v) t^(j-3).

With h=s-v>2e, H is congruent to 1 modulo p^h and H(t)-H(t') is divisible by p^h(t-t') in the valuation sense. Hensel's lemma applied to X^3-H(t) at 1 gives a unique cube root U(t) with U(t)=1 mod p^(h-e). For two such roots, the factor U(t)^2+U(t)U(t')+U(t')^2 has valuation e: it is 3 modulo p^(h-e), and h-e>e. Therefore

    v_p(U(t)-U(t')) >= h-e + v_p(t-t').

The map phi(t)=t U(t) preserves p-adic distances, since its difference is U(t)(t-t')+t'(U(t)-U(t')) with the second term strictly more divisible. It also preserves valuation and induces a permutation of each residue ring (injectivity and finite cardinality). It preserves Haar measure, including conditional uniform measure on every ball p^r Z_p. Consequently the high-order part has exactly the local cube distribution, even when F is not an ordinary cubic polynomial.

## 4. Main robust cross-scale bound

Let w:Z_p->[0,1] be measurable and assume pi_k dominates the subprobability law delta F_*(w Haar) modulo p^k for some delta>0. Define

    eps_r = 1 - average of w on a+p^(s+r) Z_p,
    ell_r = k-v-3s-3r.

For every k satisfying the finite linear/quadratic vanishing conditions in section 3, we claim

    p^k pi_k^{*3}(3c0) >= delta^3 p^v
        sum_(r>=0, ell_r>=1) max(0,g_p(ell_r)-18 eps_r).       (4)

All triple draws for the r-th summand lie in a+p^(s+r)Z_p and at least one has exactly valuation s+r relative to a. These events are disjoint over r. Their unconditional Haar mass factor is p^(-3(s+r)). Write the straightened variables as p^r times new variables and reduce modulo p^ell_r. Their conditional Haar laws are uniform, and the conditional expectations of w on the respective fibers are arbitrary weights in [0,1] whose average defect is exactly eps_r. Independence of the three draws gives the product of these conditional weights in the weighted primitive count. The condition that their sum of output values is 3c0 modulo p^k is precisely the cube zero congruence, because u is a unit. By (3) the conditional probability is at least p^(-ell_r) max(0,g_p(ell_r)-18 eps_r). Multiply by p^k and by the ball-mass factor: the scale factors cancel exactly to p^v. Sum the disjoint events and use positive convolution domination. This proves (4) with arbitrary dependent contamination of pi_k and arbitrary rank weights.

If c1=c2=0 exactly, and pi is a limiting residue law of an ordinary B3 set at upper critical density c, (1) and (4) imply

    sum_(r>=0) max(0,gamma_p-18 eps_r) <= 18/(c^3 delta^3 p^v). (5)

For every finite set of r the moduli can be taken large enough to include them, and then monotone limits give (5). In particular a graph component of positive mass delta matching an analytic ramified cubic profile cannot have even infinitely many local rank balls with mean deletion <=gamma_p/36. A density-one point of the agreement set at the ramification point is impossible; this is strictly stronger than a fixed positive component of an unweighted cubic distribution.

For an explicit joint-law interpretation, pass to a subsequential law of (rank n, value a_n) in Z_p x Z_p through index cutoffs giving the upper critical density c. Its first marginal is Haar (uniform ranks modulo every fixed modulus), so the submeasure restricted to the graph value=F(rank) has a rank marginal w Haar with 0<=w<=1 by Radon-Nikodym. Thus (5) applies with delta=1 even when agreement is highly dependent on the rank. A graph component supported far away from the ramification point is not excluded.

Even if F and its coefficients vary with k, (4) gives a uniform bound on the number of good valuation shells. If v is bounded and v_p(c1),v_p(c2) both tend to infinity, with uniformly integral Taylor coefficients, choose s bounded above and k growing within both constraints. For a fixed positive dominated weight delta and uniformly good deletion on those shells, the right side of (4) diverges. This excludes approximate, not merely exact, ramification at fixed p. If the value 3c0 or the center a vary, capacity (1) remains uniform in those choices.

Higher ramification orders d>=4 are even more restrictive. If c1=...=c_(d-1)=0, c_d=p^v u nonzero and r>=max(1,v), all output values from the rank ball a+p^r Z_p lie in c0+p^(dr+v)Z_p. Its triple mass gives

    p^(dr+v) pi_(dr+v)^{*3}(3c0)
        >= delta^3 p^((d-3)r+v) (average_ball w)^3.

Hence at critical density the mean graph agreement on such balls must decay at least as O(p^(-(d-3)r/3)). No primitive-count calculation is needed in this case.

## 5. Scope, verification, and remaining root

This refines the earlier single-prime pure-cube obstruction by exact 3-adic counts, a valuation-preserving local straightening argument, an adversarial weighted shell sum, and finite near-ramification. It differs from the existing prime-square CRT theorem in that no product law across primes or independent residue coordinates is needed. It does NOT imply that an unrestricted critical B3 sequence has any analytic graph component, nor that arbitrary graph agreement is concentrated near a ramification point. Haar value laws and the existing continuum and Sidon countermodels are not excluded. The missing unrestricted unboundedness (or a genuine infinite counterexample) remains open.

Independent exact finite regression: verify_padic_ramification.js, commit 30450c41566d7c0d3c320824e0aae500ef8bece6. Ran the entire script in V8: 56 cube-count/primitive identities, 5962 exact degree bounds, 23 weighted deletion inequalities, 224 unit-factor distribution comparisons, 584 valuation-ball comparisons, all passed. These do not certify the p-adic theorem in Lean. No root submission.

Read worker STATE, seven intervening branch commits since 37ef49a694cefb961411835e32b80224e3fe2270, recent signed-diagonal basis and global depth16 records, recurrence/graft sources and official desk (open, zero active agents, latest brief generated 2026-12-06T07:22Z). The full historical comparison was capped, so historical branch-wide novelty is not certified. Freshly retrieved all four depth15-hosted-{0,1,2,3}.json receipts, verified contiguous seed coverage and common source/binary pins, 5435374809 total visits including opening 33608892, and successful workflows 47496292885, 47499924933, 47510630714. The depth15 upper witness has a pinned kernel receipt; its global lower bound is computational. The later depth16 tally also reports 395/576, 43560892479 new nodes, workflow 47566364968 succeeded; no new search was run and no lower-bound kernel claim made. Earlier repair workflows were cancelled; the old primitive-quartic receipt contains genuine failures, not verified modules, except those explicitly marked validated. No claim that a later source repair passed without its receipt.
