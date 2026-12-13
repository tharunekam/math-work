# Exact optimal fibre count in the all-distinct shared-clock gap-one lower construction

Scope: the lower strand only. For every integer r>=3 take k=r+1 and q>=k equal fibres. Mark all repeated-label r-multisets missing. Every repeated-label k-parent is covered (one can retain a repeated pair when selecting r of its labels). For each all-distinct k-parent choose its r-child with minimum independent uniform clock, and mark it missing. All parents are covered, so the complementary r-graph is K_k-free after blow-up.

Fix a distinct child c. Each containing parent is c plus one extra label, and its r competitors other than c are disjoint from the competitor sets of every other containing parent (each competitor contains exactly that extra label). Conditional on the clock of c, the q-r nonrequest events are therefore independent. Writing s=1-t, m=q-r, the probability of retaining c is H_m=integral_0^1 (1-s^r)^m ds. Integration by parts yields H_m=mr(H_(m-1)-H_m) for m>=1, H_0=1. Thus the exact expected density is

    F_r(q) = (q)_r/q^r * product_{j=1}^{q-r} (r*j)/(r*j+1).

The expected value is attainable or exceeded by a clock realization. This is an explicit all-rank lower bound for d(r+1,r).

## Exact maximizer over all integer q in this restricted construction

    q_r = r^2(r-1)/2 - floor((r+1)/3).

Indeed F_r(q+1)/F_r(q) = r*q^r / ((q+1)^(r-1)*(r*(q-r+1)+1)). Set x=q+1 and D(x)=x*((1-1/x)^r-1+r/x). The ratio exceeds one iff r D(x)>1. For x>1, D'(x)=(1-1/x)^(r-1)*(1+(r-1)/x)-1<0, by the strict Bernoulli inequality for (1-1/x)^(-(r-1)). Therefore there is at most one crossing.

Set N=r^2(r-1)/2, a=(r-2)/3, b=(r-2)(r-3)/12, A=floor(a), B=A+1. Taylor's theorem on [0,1/x] (third and fourth truncations of (1-u)^r, with zero absent terms for r=3) gives

    N/x-N*a/x^2 <= r D(x) <= N/x-N*a/x^2+N*b/x^3.

At x=N-B, the lower bound exceeds 1 iff (B-a)*x>B*a. Since B-a>=1/3, it suffices that N>B+3Ba=B(r-1), which follows from B<=(r+1)/3 and r>=3.

At x=N-A the upper bound is below 1 iff (A-a)*x^2-A*a*x+N*b<0. If A<a, then A-a<=-1/3, x>N/2 and b<N/12, so already the first and last terms sum to a negative number. If A=a, then a>0, x>3N/4, and b/a^2=3(r-3)/(4(r-2))<3/4, hence -a^2*x+N*b<0. The simple bounds on x follow from A<=(r-2)/3 and N=r^2(r-1)/2; b<N/12 follows from (r-2)(r-3)<N. Also q_r=N-B>=r+1 (r>=3, B<=(r+1)/3).

Thus the ratio is strictly greater than one at q_r-1 and strictly below one at q_r, and strict monotonicity of D proves q_r is the unique maximum of F_r over q>=r+1. In particular d(r+1,r)>=F_r(q_r). This does not assert that equal fibres, this repair process, or its optimum solve the unrestricted Turan density. For r=3 it improves the same construction at q=7 from 1458/4459 to 2187/6656; not a claim of improvement over the overall W67 or literature best.

The formula implies q_r~r^3/2 and F_r(q_r)->1 as r->infinity: the distinct mass is at least 1-r(r-1)/(2q_r) by the union bound; the repair survival product is at least exp(-sum_{j<=q_r-r}1/(r*j)) >= exp(-(1+log(q_r-r))/r) using log(1+u)<=u. No upper or forcing strand is touched.

## Executed exact replay

The attached standalone JS checks the two exact adjacent ratio signs and the two integer-scaled Taylor sufficient inequalities for r=3..100, small explicit ratio scans, and independent inclusion-exclusion polynomial integrals vs the product recurrence. It evaluates directed lower/upper products at scale 10^40 for r=3..50 and independently checks exact fractions through rank 8. See receipt. No claim of full Lean formalization; candidate scalar bridges separately requested.

## Arbitrary fibre weights under the same clock rule

For a fixed q, replace equal weights by arbitrary nonnegative weights w_i summing to one, while preserving the uniform independent clock law. Every distinct child has the same retention probability H_(q-r), independent of its weight. The retained density expectation is therefore r! e_r(w) H_(q-r), with repeated children missing. The elementary symmetric polynomial is maximized by equal weights: with all other coordinates fixed, replacing two weights by their average preserves their sum and increases their product, and e_r depends on them as e_r(rest)+(w_i+w_j)e_(r-1)(rest)+w_i*w_j*e_(r-2)(rest), whose last coefficient is nonnegative. Iterated averaging converges to equal weights and continuity gives the claim. Thus the same q_r and F_r(q_r) maximize this clock estimator even allowing arbitrary fibre weights. This does not optimize the clock law or repair strategy.
