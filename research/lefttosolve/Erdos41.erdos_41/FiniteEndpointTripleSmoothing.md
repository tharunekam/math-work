# Finite triple-sum density with an explicit error term

Let A be an n-point B₃ subset of [0,N] in the integers, N≥1, and let c=280123409/10⁹. For every integer h≥1 put

    E(n,h) = min(2n²/(3h), 2n/(3h)+(8√2/3)√(n/h)).

Then

    |3A∩[0,N]| ≤ c (N+3h)(1+E(n,h)) + n²/2+n/3.                    (1)

In particular the bound c((√N+√2 n)²+3)+n²/2+n/3 holds at every height. A second choice h=ceil(n^(1/3)N^(2/3)) gives the uniform rate |3A∩[0,N]|/N ≤ c + O(N^(−2/9)), including arbitrary changing finite rows. These are fully finite consequences of the moment argument in [EndpointTripleMomentBound.md](EndpointTripleMomentBound.md).

## Counting short differences

For a nonempty n-point B₃ row anywhere in the integers and every positive integer H, write P(H) for the number of unordered distinct pairs a<b with b−a≤H. Then

    P(H)² ≤ 4nH.                                                      (2)

Put M=max_j |A∩[j,j+H]|. Every lower endpoint a has at most M−1 choices of b. Hence P≤n(M−1). Choose an interval [j,j+H] attaining M. For every pair a<b under consideration append each anchor x in this interval except x=b, forming a+x−b. This gives at least (M−1)P tickets in the integer interval [j−H,j+H−1], of size 2H. The positive summands are allowed to coincide. Both positive summands differ from the subtrahend. For a fixed label B₃ uniquely determines the subtrahend and the unordered positive pair, so the ordered assignments admit at most two tickets. Thus (M−1)P≤4H. Multiplying the two inequalities proves (2), including M=1.

## The exact continuous smoothing

If n=0 then (1) holds immediately. For n>0 choose U uniformly on [0,h] and a uniformly random element a of A, independently. Let X=(a+U)/(N+3h), so X is supported on [0,1]. Its independent copies use independent jitters. If an original ordered triple sums to at most N, its jittered sum after normalization is at most 1 almost surely.

Write v for the density of U₁+U₂. It is the symmetric triangular density supported on [0,2h], and K=v*ṽ satisfies K≥0, supp K⊂[−2h,2h] and sup K≤‖v‖₂²=2/(3h). Since h is an integer the periodization over integer translates of the uniform density on [0,h] is 1 almost everywhere. Periodizing v and then K therefore gives 1; in the case of K this holds everywhere by continuity, so Σ_(d∈ℤ)K(d)=1 exactly.

Let C(d) count ordered quadruples with a+b−c−e=d. For quadruples without common vertices across the two sides, fixing a and d leaves b−c−e=d−a. The noncancellation B₃ argument permits at most two ordered choices for each fixed a, by interchanging c and e. If d is neither zero nor a true nonzero A-difference then every quadruple is of this form, so C(d)≤2n.

At an actual difference d=r−s≠0, B₃ forces every quadruple to align. Indeed a+b+s=c+e+r implies {a,b}={r,x} and {c,e}={s,x} as multisets for some x∈A. The converse holds. The n−2 choices x outside {r,s} each contribute four ordered pairs of ordered slots, while x=r and x=s each contribute two. Therefore C(d)=4n−4. At d=0, pair uniqueness gives C(0)=2n²−n. The zero and nonzero conclusions also follow from the exact shift decoder in [PairSumShiftGap.md](PairSumShiftGap.md).

Relative to the baseline 2n at every d, positive excess is thus at most 2n² at d=0 and at most 2n for every nonzero true difference. There are n(n−1) such differences in total by B₂, of which at most 2P(2h)≤4√(2nh) meet the support of K. Its maximum 2/(3h) yields

    Σ_d C(d)K(d) ≤ 2n (1+E(n,h)).

For the first branch of E, combining the exact excesses at d=0 and the n(n−1) possible true differences gives at most 2n³ times sup K above the baseline (for n=1 there is no positive excess). For the second branch bound the zero and nonzero excess independently as above.

The probability densities of X+Y and X−Y, for independent X,Y, both have squared L² norm exactly (N+3h)n^(−4)Σ C(d)K(d), since the fourfold autocorrelation is the same. Therefore both squared norms are at most 2/z for

    z = n³/[(N+3h)(1+E(n,h))].

The proof in EndpointTripleMomentBound.md starting at (2) only uses these bounds on the pair densities, support of X in [0,1], and normalization to probability. It gives z P(X+Y+Z≤1) ≤ 6c. Finally let T be the count of original ordered triples under the cutoff. For triples with three distinct vertices, the ordered count contributes six times the count of actual labels. Each doubled triple gives at most three missing permutations and each tripled vertex at most five, so 6|3A∩[0,N]| ≤ T+3n(n−1)+5n. The jittered count bound now proves (1).

Taking h=ceil(√2 n√N/3) uses (N+3h)(1+2n²/(3h))≤(√N+√2 n)²+3. For the second choice of h, put r=(n/N)^(1/3). The two factors are at most N(1+3r)+3 and 1+(8√2/3)r+(2/3)r² respectively. Triple counting gives n³≤6(3N+1), so r=O(N^(−2/9)) uniformly and the remaining n²/N and n/N terms are smaller. This proves the stated convergence rate.

For example, at every N≥2³⁰ fewer than 307N/1000 labels in [0,N] can belong to 3A. Indeed the n²(n−1)/2 signed labels a+b−c with unordered a,b both distinct from c are different and all lie in [−N,2N]. Thus n²(n−1)≤6N+2, and n≤2N^(1/3) for N≥64: if n>2N^(1/3) then n²(n−1)>8N−4N^(2/3)>6N+2. At N≥2³⁰ we have r≤1/80, since 2·80³≤2²⁰. Use √2≤10/7 in (1). The accompanying receipt gives the exact rational comparison, and exhausts all anchored B₃ subsets of [0,22] as a direct check on the short-difference and quartic counting constants.

## An effective vertex bound

Let c_W=0.574636066. White's sharp autoconvolution inequality implies that any probability density supported on a unit interval has pair convolution with squared L² norm at least c_W. Normalize the same jittered vertices by N+h so their support lies in [0,1]. The energy estimate above now gives the entirely finite inequality

    n³ ≤ (2/c_W)(N+h)(1+E(n,h)).

Consequently for **every N≥2⁴⁷** a B₃ row in [0,N] satisfies n³ < (7/2)N. Indeed n≤2N^(1/3), hence r≤1/1024 because 2³·1024⁹≤(2⁴⁷)². With h=ceil(n^(1/3)N^(2/3)), it is enough to check

    (2/c_W)(1+1/1024+1/2⁴⁷)(1+80/(21·1024)+2/(3·1024²)) < 7/2.

The exact rational comparison appears in the same receipt. The asymptotic coefficient 2/c_W is White's established ordinary B₃ corollary. The displayed error control and threshold follow from the integer-width finite smoothing above. [White, Canadian Mathematical Bulletin 67 (2024), Theorem 1.1 and Corollary 1.2](https://doi.org/10.4153/S0008439523000565).
