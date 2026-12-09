# Intrinsic row charge improves the average phase-mass exponent

Written deduction from the earlier marked midpoint and sifted Fourier bounds; not Lean-verified. The arbitrary-phase modular child and prize remain open.

Use the exact setting of AveragePhaseBudget.md and PrimeScaleForIndependentBlocks.md: a dyadic period band (X/2,X], designated prime bin [P,2P) truncated at Y=X^kappa, E the enclosing sieve set, M asymptotic to X log(2P)/log(2X), and a nonempty family of r distinct good rows of even length L, X^(3/10)<=L<=X^(2/5), with arbitrary signed integer starts and union size s. Each row's designated prime divides its step and its starting residue lies in C_p. Put rho=r/M<=1, sigma=max(1,s/r), S=sum_p |C_p|/p, h=floor(log X/log P), V=2S+h, t=VS/P. Assume kappa sufficiently small as in the earlier note (in particular kappa<1/10). For each fixed 0<epsilon<1/2 define theta=(1-2epsilon)/(2-epsilon).

**Claim.** L^3 <<_epsilon sigma^3 M min(1,t^theta). One may take the minimum with the earlier average-budget bound using (S^2/P)^((1-2epsilon)/(3-epsilon)). Exceptional rows retain the earlier estimate. No additional conditions on the start heights or phases are imposed.

## Intrinsic incidence bound

For any site u let Z(u) count the primes p in the bin for which u mod p lies in C_p. For a row of step e, primes dividing e contribute at most h L incidences: the product of its distinct bin prime divisors is at most e<=X, and each is at least P. For a prime not dividing e each allowed residue occurs at most ceil(L/p)<=2L/p times (L>=2P for large X). Thus on EACH row

    sum_{u in S_e} Z(u) <= L(2S+h)=LV.

In particular the family incidence sum is <=rLV, not merely O(MLS). This removes a factor rho^{-1} from the marking loss when S/rho is larger than V. The earlier sieve incidence bound can still be used when it is smaller.

## Marked paths and density balance

The fixed-moment sparse bound in AveragePhaseBudget.md, equation (1), is

    L^3 <<_epsilon sigma^3 M rho^(1-2epsilon),

and its true two-site multiplicity trimming costs A_0 <<_epsilon rho^(-epsilon). Use the high degree threshold H=L/(K sigma) with a sufficiently large absolute K. Markov with the intrinsic charge removes at most a small constant fraction of all rL incidences by requiring Z(u)<=C V. At a high site u with degree g the incident rows are partitioned by their designated pairs (p,u mod p), into at most Z(u) classes. At least half the incidences have class size >=g/(2Z(u)). If H/V is bounded we have L<<sigma V. Otherwise such incidences have >>H/V other rows in the same class. The midpoint construction of the independent-block note (same parity endpoints, trimming low endpoint/midpoint degree and high original two-site multiplicity) therefore gives >>r L^3/(sigma V) marked paths. Indeed a fixed fraction of incidences survive the two site restrictions and the class-size test; each has on the order of L equal-parity partners before endpoint trimming. Choose the absolute trimming constants large enough that the discarded triples are a smaller fixed fraction of rL^2.

The original left-row decoding after the p-specific fold, and the residue-energy estimate of that note, apply unchanged for each marked (p,a). Thus

    r L^3/(sigma V) << A_0 sum_{p,a in C_p} E_{p,a}
                     <<_epsilon rho^(-epsilon) sigma^2 M^2 S/P.

The last inequality is exactly (3) in AveragePhaseBudget.md; its Fourier error is absorbed because P^2 log^5(2L)/L is bounded in the stated range. Hence

    L^3 <<_epsilon sigma^3 M t rho^(-1-epsilon).

For t>=1 use the sparse bound. For 0<t<1 split at rho_*=t^(1/(2-epsilon)). Below it the sparse exponent gives t^theta; above it the marked bound gives the same t^theta. In the alternative L<<sigma V, since S>=1/(2P) for a nonempty bin and h>=1, t>=1/(2P^2); theta<1/2 implies M t^theta >> X/(P log(2X)). Also t<1 implies S<sqrt(P/2), so V^3 << P^(3/2)+log^3(2X). For P<=X^kappa, kappa<1/10, this is O(M t^theta). Thus the bounded marked-degree alternative is covered too. Adjust constants for bounded X. This proves the claim.

## Polynomial consequence and scope

For fixed alpha>0, P>=X^alpha, P<=X^kappa and S<=C P^nu with fixed 0<=nu<1/2, h<=1/alpha and t<<_{alpha,C} P^(2nu-1). This yields sufficient row length O(X^(1/3-alpha(1-2nu)theta/3)) in the stated L range, or at its lower endpoint X^(3/10) if necessary. The exponent saving can approach alpha(1-2nu)/6, versus alpha(1-2nu)/9 from the old average-budget estimate alone. For example nu=2/5 and epsilon=1/8 gives theta=2/5, saving 2 alpha/75 in length; the old exponent gives 2 alpha/115. The signature-bucket theorem is not a polynomial improvement at this mass scale (its linear mass cost is too high). The new estimate is a restricted phase-mass gain, not an improvement for unrestricted phases. No assertion that all prime directions have such a designated factor is made.

For a family supported in this single band and bin, take L even above the displayed local obstruction bound with a large constant; any Hall-deficient subfamily would have sigma=1 and contradict the claim. The earlier Hall summation applies to multiple bins by using the smaller local threshold, and the gap-lift transfers to sufficiently large cyclic moduli divisible by label primes. No unrestricted root or modular-child solution, historical priority, or stock acceptance is asserted.

The accompanying finite native Python audit checks the new intrinsic incidence inequality for actual signed and huge-start rows, Markov and rich-group inequalities, and the rational density balance at epsilon=1/8. It does not certify the inherited analytic Fourier estimate or the asymptotic theorem.
