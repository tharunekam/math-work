# Counts and frequencies for an uncapped basis

For every cofinite additive basis A, let H(N) count the targets n≤N with R(n)≥6, let P(N)=max_{n≤N}R(n), and let Q(N)=Σ_{n≤N}(R(n)−2)(R(n)−4)1_{R(n)≥6}. The ordinary lower bound in SumsOfTailWeights.md gives

    H(N) (P(N)−2)(P(N)−4) ≥ (9/40−o(1)) N.

This follows by comparing every positive term of Q with its maximum. Thus, for instance, if H(N)≤C N^{1/2+δ} for all sufficiently large N with 0≤δ<1/2, then P(N) is bounded below by a positive constant times N^{1/4−δ/2} for all sufficiently large N. If P(N)=O(log N), then H(N) is bounded below by a positive constant times N/(log N)².

## Why an uncapped frequency bound requires care

Erdős and Nathanson already constructed asymptotic bases of order h in which the set of targets with multiple unordered representations has counting function O(x^{1−1/h+ε}) for every ε>0. In particular at h=2 the ordinary density of targets with at least six ordered representations can be zero. Their result is stronger in controlling every large x. The elementary construction below gives order √N for the number of departures from exactly two ordered representations on an infinite sequence of cutoffs. [Erdős and Nathanson, Minimal asymptotic bases for the natural numbers, Journal of Number Theory 12 (1980), 154–159](https://doi.org/10.1016/0022-314X(80)90048-7)

Start with S={0,1}, M=1. At each stage S⊆[0,M] and its sums cover [0,M]. Put q=M+1, N=4q², and retain the following summands through N:

1. All old elements of S.
2. One shifted representative q+r for every 0≤r<q with r∉S.
3. The positive multiples of q through N.

All added elements exceed M. For a target in [q,N] with residue r modulo q, write it as a multiple of q plus its chosen representative r or q+r. The two summands are available, including zero when needed. The old sums cover every smaller target. Repeat with the enlarged set and M=N. The union A is a basis for every nonnegative integer. All pairs representing n≤N are permanently determined at the end of that stage.

There is exactly one nonmultiple summand in each nonzero residue class, and every such summand is less than 2q. If 4q≤n≤N and q does not divide n, two nonmultiple summands have sum less than n, while two multiples cannot have that residue. Thus the unique unordered representation consists of the representative and a multiple of q. They are distinct, giving exactly two ordered representations. Up to the cutoff N=4q² there are at most 4q+⌊N/q⌋+1 ≤ 4√N+1 targets with R(n)≠2. At multiples of q near N there are already at least ⌊N/q⌋+1 ordered representations using multiples including zero, so the representation counts are unbounded.

The square-root exponent at this sequence of cutoffs is best possible for departures from R=2. For any cofinite basis and large N, put k=|A∩[0,⌊N/2⌋]|. The k(k+1)/2 unordered pairs from these elements have to cover at least ⌊N/2⌋−O(1) different targets. Consequently k≥(1−o(1))√N. The k distinct values 2a at these summands all have odd ordered representation counts. Thus every large cutoff contains at least (1−o(1))√N exceptions to R=2.
