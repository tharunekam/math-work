# Two independent masks in one Euler-ratio window: shared factors, exact numerator cancellation and spatial packing

Let R be the ordinary independent Euler product with P(B_p=1)=1/p; for squarefree m set R_m=phi(m)/m. Fix an interior x where the ordinary CDF has finite d>0 as derivative. Let J_h=x+hI for a bounded interval I of positive length, Q_h=P(.|R in J_h), H=log(1/h), and m the product of the selected primes <=1/h. Reuse of the same letter for a squarefree label and its support is explicit below. All priors, posterior probabilities and products use the original Euler law.

## Two continuous coordinates and an arithmetic determinant

The coordinate (R_m-x)/h under Q_h converges in distribution to uniform measure on I. Indeed the same assertion for R follows from ordinary differentiation at x, and R_m-R <= sum_{p>1/h} B_p/p by telescoping. For an individual p>1/h, remove the marked bit using odds 1/(p-1). The remaining ratio must be in e_p^{-1}J_h, contained in x+[-C h,C h], and requiring the now absent bit can be dropped under the full base law. Thus Q_h(B_p=1)<=C_x/p uniformly, giving E_{Q_h}sum_{p>1/h}B_p/p << sum_{p>1/h}p^{-2} << h/H by the prime number theorem. In particular tightness and non-atomicity imply

    sup_m Q_h(actual prefix equals m) -> 0.                                    (1)

This remains true for the full spatial distribution after imposing a fixed macroscopic void: for c<a<b<=1 with c=30/43, the pointwise Poisson theorem (blob 1c21010ef6c35f3cf1247214bc334372ea70336d) in every fixed subinterval of I shows that the void probability tends to a/b and the normalized spatial coordinate given that void is uniform on I.

Take two independent Q_h masks with prefixes m,n. For distinct m,n put g=gcd(m,n), a=m/g, b=n/g, and write R_a=u/A, R_b=v/B in lowest terms. The denominators A,B are coprime because a,b are. Distinct squarefree Euler ratios are unequal: cancel their common primes and inspect the largest prime occurring only on one side, whose valuation is -1 on that side and 0 on the other. Thus

    D(m,n)=AB/gcd(u,v),    |R_m-R_n| >= R_g / D(m,n),    D(m,n)<=ab.           (2)

D is a positive rational scale; integrality is used for (uB-vA)/gcd(u,v). The quantity ab is the product of all primes selected by exactly one of the two masks. Equivalently the lcm version reads

    lcm(m,n)|R_m-R_n|=phi(g)|b phi(a)-a phi(b)|
       >= gcd((lcm(m,n)/m) phi(m),(lcm(m,n)/n) phi(n))
       >= 2^(min(omega(m),omega(n))-1).

Indeed each odd prime factor contributes one factor 2 to its totient. The lower bound is valid also for empty labels. The probability of equal prefixes tends to zero by (1), and R_g>=min(R_m,R_n)>=x-o(1) with probability tending to one. The difference (R_m-R_n)/h converges to the difference of two independent uniform points U,V of I. Consequently for every fixed T>0

    liminf Q_h^2(m!=n and hD(m,n)>T) >= P(|U-V|<x/T).

To verify the strict threshold first use |U-V|<(x-epsilon)/T and then send epsilon to zero. The right side is 2z-z^2 when z=x/(T |I|) lies in [0,1], and is 1 for z>=1. In particular log(ab)/H>=1-o(1) in probability; for any fixed eta>0 the probability of a private product below h^(-1+eta) tends to zero. These statements remain true if both masks are sampled independently given the same fixed macroscopic void, in which case all private primes of that void band are absent. For any such window, the already proved two-sided W28 rank gap log(1/|R_m-x|) <<_x 2^omega(m) at every squarefree label gives omega(m)>=log(H)/log(2)-O_x(1) with probability tending to one. The lcm inequality hence gives lcm(m,n) >>_{x,I} H/h with probability tending to one, using a fixed bound on the normalized prefix coordinates that holds with probability tending to one. Here the rank gap is the pre-existing input in prime-intensity-tilt.md; the determinant calculation is separate.

## Uniform packing around any template, with a rank gain

For a fixed squarefree template S and arbitrary squarefree m let d=m triangle S denote the product of primes in their symmetric difference. For an interval in [x_0,1] of length h, where x_0>0, the number of distinct labels with R_m in that interval and d<=Y is at most 1+hY^2/x_0. Indeed for any two such m,n the private product ab divides the product of their two changes and is at most Y^2; (2) gives spacing at least x_0/Y^2. No bound on S or on its number of forced factors occurs.

Here is a stronger version when all changed supports have at least k primes. For fixed 0<epsilon<1,

    # {m: R_m in that interval, d<=Y, omega(d)>=k}
                  <<_{epsilon,x_0} 1+hY^2 2^(-(1-epsilon)k).                    (3)

Bucket the number of deleted primes, truncated at k, into intervals of width epsilon k and a final singleton value k. There are O(1+1/epsilon) classes (empty integer bins are harmless). For m and n in one class write d=m triangle S, e=n triangle S, t=gcd(d,e); then ab=de/t^2. The number of m-only primes is the sum of the number added by m and the number deleted by n minus omega(t). The n-only count interchanges m,n. If both deletion counts are >=k, each such sum is >=k-omega(t). Otherwise their deletion counts differ by <=epsilon k, so both sums are >=(1-epsilon)k-omega(t). The reduced numerator of R_a is divisible by 2^max(0,omega(a)-2): at most one 2 is lost on reducing the squarefree denominator and at least omega(a)-1 factors 2 occur initially. Apply the same to b. Formula (2) gives

    D(m,n)<=4Y^2 2^(-(1-epsilon)k) 2^omega(t)/t^2 <=4Y^2 2^(-(1-epsilon)k).

Spacing and summing over the bounded class count prove (3).

At the prospective derivative point, the Q_h mass of any such template ball with Y<=C/sqrt(h) tends to zero, uniformly in S. The same assertion holds with the additional omega(d)>=k restriction and Y<=C 2^((1-epsilon)k/2)/sqrt(h), even for k varying with h. To prove it truncate the prefix coordinate to a fixed bounded interval containing I in its interior; its exceptional mass tends to zero. The counts just established stay bounded independently of S,h,k at these radii. Apply (1). The result also holds on any additional Q_h event of probability bounded below, after conditioning on that event.

## Incompatibility with sparse perturbations of arbitrarily large compulsory supports

For every fixed C, the actual Q_h prefix law stays a positive total variation distance from every fixed-size mixture of laws obtained as follows. Pick a deterministic template S_h, possibly of unbounded height. Perturb its bits through 1/h so that, in an increasing-prime revealing order, each conditional flip probability is <=min(1,C/p). A coupling by independent uniforms dominates the changed set by the independent C/p mask. For a small fixed tau>0, the latter has no prime in (h^(-tau),1/h] with probability tending to tau^C by Mertens; for C=0 use 1. Its expected log-product up to h^(-tau) is <=C tau H+O_C(1). Independence of the two ranges and Markov give a probability bounded below by a positive constant depending only on C that the entire change product is <=h^(-1/2), taking tau sufficiently small. By the template bound the Q_h mass there is o(1), uniformly over S_h. For a mixture with a fixed bounded number of templates, use the union of their balls: its model probability is still bounded below, while its Q_h probability tends to zero. This includes deterministic forced-prime blocks of arbitrary height followed by ordinary independent residual bits.

For example the exact-probability h divisibility events in blob 962950d9da0947cdf49f1c18e0132a68cd8b7fc3 have all the fixed-band ordinary Poisson laws and enough total height, yet fail this spatial necessity. With two independent copies of such a model the deterministic forced bits always agree, and the remaining disagreement bits are independent with probabilities at most 2/p. The same two-range argument gives positive probability of private log-height below 1/2. The complement still includes clouds whose hidden height is carried by many different, privately selected labels; no finite-positive first-derivative conclusion follows yet.
