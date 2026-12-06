# Matching in short intervals of starting positions

Let f(n,m) be the least open interval length admitting distinct multiples of
1 through n, and let tau_n(x) count divisors of x from 1 through n. Fix n,k,M,b
positive and u nonnegative. Choose m uniformly from u+1 through u+M. Write
H_n = sum_{d=1}^n 1/d. Then

    Pr(f(n,m) > 2nb+1)
      <= (2nb/(b+1)^(k+1)) ( H_n^(2^k-1) + n^k/M ).

This holds for every u, with no upper bound on u. The floor and endpoint
conventions are included below. The polynomial-length consequence concerns
arbitrary starting intervals much shorter than the divisibility period.

## Local divisor moments

For a positive integer q, the number of multiples in (u,u+M] equals
floor((u+M)/q)-floor(u/q), at most floor(M/q)+1. Expanding tau_n(x)^k
into ordered tuples of divisors gives

    sum_{u<x<=u+M} tau_n(x)^k <= sum_{d_1,...,d_k<=n} floor(M/lcm(d_1,...,d_k)) + n^k.

All tuple coordinates range from 1 through n. After dividing by M one can
replace the floor sum by the sum of reciprocal least common multiples.
That reciprocal sum is at most H_n^(2^k-1). For each nonempty subset S of
tuple coordinates form c_S from all prime-power levels with precisely S as
their set of supporting coordinates, giving one factor p per level.
Every c_S divides some d_i. Their product is the least common multiple and
one recovers each d_i by multiplying the c_S whose support contains i.
Summing over the full independent box 1<=c_S<=n gives the bound.

## Deleting overloaded columns

In 2nb consecutive slots, each d<=n divides at least 2b of the slot values.
Call a slot overloaded if tau_n>=b+1. If there are at most b such slots,
delete them. Each row still has at least b incident slots and each remaining
slot has at most b incident rows. For every set D of rows, counting its
incidences gives b|D|<=b|N(D)|. Hall's theorem provides the matching.
Consequently failure forces at least b+1 overloaded columns, so their
combined kth moment is at least (b+1)^(k+1).

Sum this lower bound over all failing starts. For each of the 2nb slot
offsets separately, its values over all M starts form a consecutive interval
of length M. The local divisor moment estimate applies to each interval,
proving the probability bound. The final +1 converts a count of usable
slots into the length of an open interval.

## Consequences

For every epsilon>0 and A>0 choose any positive integer k with
k*epsilon>A+1. Set b=ceil(n^epsilon). Uniformly over every interval of
M>=n^k consecutive starts, the fraction failing at length 2nb+1 is at most
n^(-A) for all sufficiently large n. Indeed the harmonic factor for this
fixed k is n^o(1) and n^k/M<=1. Thus each such interval contains a good
start, even when its left endpoint is arbitrarily large.

There is also a uniform local mean bound. For k>=2 and M>=n^k put
C=2n(H_n^(2^k-1)+1), T the least positive b that succeeds at length
2nb+1, and B=ceil(C^(1/k)). Then Pr(T>b)<=min(1,C/b^k) for b>=1.
Summing and integrating the tail gives E T<=B+1+B/(k-1) and
E f<=2n E T+1. For large n take

    k=floor((log log n - 2 log log log n)/log 2).

Then (2^k-1)log H_n=o(log n) and k~log log n/log 2. In every interval
with M>=n^k the average f is at most

    n exp((log 2+o(1)) log n/log log n),

uniformly over the left endpoint. These statements leave open the uniform
bound for each individual start in Erdős 711(i).

The exact finite divisor-moment bound is the statement `interval_moment` of
`LocalMoments.lean` together with `tupleLcms_length`. The matching,
harmonic-box and asymptotic steps above are written arguments.
