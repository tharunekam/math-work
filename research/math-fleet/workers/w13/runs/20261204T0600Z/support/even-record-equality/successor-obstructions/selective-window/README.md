# Selective small-prime compensation above the critical window scale

Isolated delegated research for Erdős 647, root open. Improves critical-window/README.md by a diverging logarithmic factor, using selected high-small-prime-count shifts rather than the whole consecutive block. No principal ownership change, root certificate, or publication.

## Theorem
Write L=log X, ell=log L, a=log(2)/(1+log(2)), I=2 log(2)-1 and gamma0=(1-log(2))/(1+log(2)) (approximately 0.18123). Fix C>0 and 0<gamma<gamma0. For all sufficiently large integer X, there exists a window length
J=floor(L^a exp(b mu)), where y=floor(sqrt(ell)), mu=sum_{p<=y}1/p and I+gamma<b<a(I+1).
Uniformly for integers A>0 with log A<=L^C, and all integral B, the number of x=1,...,X such that n=Ax+B>2J and tau(n-j)<=j+2 for every J<j<=2J is at most

    X exp(-c L^a (log ell)^gamma / ell).

Here c>0 may depend on C,gamma. This strengthens the previous critical-window estimate by the unbounded factor (log ell)^gamma. It also works for strict attaining records of gap <=J, without assuming their successor constraints.

## Proof
1. Select shifts using a tilted distribution on small primes. Put Q=product_{p<=y} p. Then log Q<=y log y=o(ell), so Q=L^{o(1)}. For a uniformly random residue u mod Q, Z(u)=sum_{p<=y} 1_{p|u} is the sum of independent Bernoulli variables of probabilities 1/p by CRT. Write P for its uniform law, and tilt the law on residues by 2^Z. The normalizer is M=prod_{p<=y}(1+1/p), with log M=mu+O(1), using convergence of sum 1/p^2. The tilted law P' is a product of Bernoulli probabilities 2/(p+1); its mean is 2mu+O(1) and variance <=2mu. Mertens gives mu=log log y+O(1), which tends to infinity. Let S be the set of residues with |Z-2mu|<=mu^(2/3). Chebyshev gives P'(S)=1-O(mu^(-1/3)). Inverting the change of measure, on S the density ratio dP/dP'=M*2^(-Z) is exp(-I mu+O(mu^(2/3))). Consequently delta=|S|/Q=exp(-I mu+o(mu)). This conclusion is a finite tilted-measure argument, not a normal approximation.

2. For each possible residue n0 mod Q fix the deterministic subset D={j:J<j<=2J, (n0-j) mod Q in S}. Let K=|D|. Each of |S| residue classes occurs J/Q+O(1) times, so K=delta J+O(|S|). Since Q/J=o(1), uniformly over n0,
    log K=a ell+(b-I)mu+o(mu).
For x in the class n mod Q=n0, every j in D contributes at least 2mu-mu^(2/3) distinct small prime factors to n-j. Thus their combined contribution is at least K(2mu-mu^(2/3)).

3. Recover the missing medium primes without double counting. Put U=floor(J/Q), which eventually exceeds y. For each prime y<p<=U, p is coprime to Q. Within each selected residue class the consecutive progression of j's has step Q; in N terms at least N/p-1 of them satisfy p|n-j. Summing over classes gives at least K/p-|S| hits, for every integer n. Summing over medium primes loses at most |S| pi(U)<=|S| J/Q=O(K). As log Q=o(ell) and log J=a ell+o(ell), log log U=log log J+o(1). Mertens now gives a deterministic combined lower bound
    D0 >= K(2mu-mu^(2/3) + sum_{y<p<=U} 1/p)-|S| pi(U)
       = K(log log J+mu-o(mu)),
where the equality denotes the asymptotic of the displayed lower bound (not necessarily the true count). This disjoint small and medium compensation is valid even for primes dividing A.

4. Apply the earlier finite CRT/Bonferroni argument to the selected shifts. Let h be the least even integer >=100K mu, z=floor(X^(1/(4h))), and P0={p:2J<p<=z, p not dividing A}. Since log h=a ell+o(ell), z>2J eventually. Mark p if Ax+B is congruent to a member of D modulo p; each mark is distinct from the deterministic counts, and contributes to exactly one predecessor. Let R(x) count marks. The divisor bound 2^omega<=tau shows that every survivor in this residue class has R<=H=K log(2J+2)/log 2-D0, using the explicit real lower bound in step 3 for D0. If H<0 there are no such survivors. Otherwise H/K<=ell eventually because a/log 2<1 and D0 is eventually positive.

Set T=sum_{p in P0}1/p. The removed primes p|A above 2J have bounded reciprocal mass uniformly: below L^(C+1) the Mertens difference is O_C(1), and above it the number of divisors is <=L^C/log 2, giving O(1/L). Consequently
    T >= ell-log h-log log(2J)-O_C(1).
Combining with step 3 gives
    T-H/K >= ell-log h-log(2J+2)/log 2+mu-o(mu).
Here log h=log K+log mu+O(1)=a ell+(b-I)mu+o(mu); log(2J+2)=a ell+b mu+O(1).
Since a(1+1/log 2)=1, it follows that
    T-H/K >= (I+1-b(1+1/log 2))mu-o(mu).
The coefficient is positive by the choice of b. Fix d>0 smaller than half this coefficient and <=1; then T-H/K>=d mu eventually.

5. Put t=d mu/(4ell), s=-log(1-t); eventually 0<t<=1/2. For all x in the selected class passing the budgets, 1<=exp(sH)(1-t)^R. Outside that class we do not assert the budget, but bound its survivor count by summing the same nonnegative expression over ALL x. For a q-subset of marked primes with product D1, CRT gives exactly K^q residue classes modulo D1, because the p's exceed 2J and do not divide A. The error in counting these classes in [1,X] is <=K^q. By even-order Bonferroni and the elementary symmetric sum bound (as in critical-window),
    mean_x (1-t)^R <= exp(-t K T)+(h+1)(K z)^h/X + sum_{q>h} Lambda^q/q!,
where Lambda=t K T. No independence assumption about actual prime values is made. Since s<=t+t^2,
    sH-tKT <= -t K d mu+t^2 K ell <= -(3d^2/16)K mu^2/ell.
The tails are negligible uniformly: T<=ell+O(1), so Lambda<=2K mu, h>=100K mu, hence sum_{q>h} Lambda^q/q!<=2^(-h) by q!>=(q/e)^q. Also sH<=2K mu. The multiplied CRT error is at most exp(-3L/4+h log K+log(h+1)+2K mu)=exp(-Omega(L)), since h log K=L^{a+o(1)}=o(L). Thus each residue class contributes <=X exp(-c1 K mu^2/ell) for some c1>0. The sum over at most Q classes still has bound X exp(-c2 L^a (log ell)^gamma/ell): indeed b-I>gamma and mu=log log ell+O(1), so K >= L^a (log ell)^gamma for large X, and log Q=o(ell) is negligible relative to K/ell. This proves the theorem.

The choice of b is possible exactly for gamma< a(I+1)-I=(1-log 2)/(1+log 2). More generally an exponential tilt lambda would yield the same calculation with I(lambda)=lambda log lambda-lambda+1 and achievable exponent a(lambda-1)-(1-a)I(lambda); the derivative vanishes at lambda=2 and the second derivative is negative, so this specific tilt is optimal within that calculation. This is not a claim of optimality for all sieve methods.

## Consequence and residual gap
For any fixed-modulus gap-six or gap-eight prime family from the earlier packets, PNT in the fixed reduced progression and the bound above show that the proportion of prime parameters passing the larger selected window is O(log X exp(-c L^a (log ell)^gamma/ell)). An actual budget failure there is a strict earlier score excess once J exceeds the gap. This is an unconditional stronger sparsity result, NOT a uniform exclusion of all parameters, and supplies no positive root witness. The exceptional count bound still diverges. The next obligation is actual exceptional-parameter control or constructive tail verification, not a repetition of fixed-window/critical-window estimates.

## Checks
Mertens theorem is used in the standard form sum_{p<=z}1/p=log log z+O(1), same as the previous packet. Finite exact replays check the tilted probability identity, selected interval class error and medium-prime compensation in two separate implementations. The Lean draft contains the finite summation bridge conditional on per-class counting inequalities; it does not formalize the analytic theorem. No Lean/lake/elan binaries available; network git failed DNS; prior head has zero push Actions runs. No independent subagent tool exposed. Public desk page and brief report root open but give inconsistent live-agent counts; connected browser read failed for missing originating context. Operations entry still records original run (expiry 10:13:05Z); legacy registry has no exact target entry. No authenticated live-site reacquisition or heartbeat was possible, so this is delegated support only. No main STATE/registry changes, no upstream submission.
