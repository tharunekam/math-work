# Universally separated translates and the size of an offset set

For an eligible pair of indices s,t≥2, at least one of the Fibonacci numbers F[s], F[t] is odd. Write S for the set of the corresponding shifts F[s]+F[t]². A positive distance d is attained if two elements of S differ by d. Two translated inputs separated by d can have representations sharing the same odd prime if and only if d is attained. In the forward direction the common prime cancels. In the reverse direction the fixed prime 3 suffices.

## A finite progression with one step for all translates

For any L, choose k≥136 with L+1≤2^k. There is a positive d≤226(L+1)(3k)^4 such that none of d,2d,…,Ld is attained. The same d works for every starting value and every choice of prime summands. This follows by counting: for 0<H<2^j the number of positive attained differences at most H is ≤((4j+11)(2j+6))². A positive step d≤U may fail only when one of its first L multiples is an attained difference up to LU. Choose U and j=3k so that fewer than U steps fail. A separate explicit polynomial bound d≤226(L+1)(64(L+1))^4 gives a direct statement for every L.

The relevant sources are `SparseDistances.lean` and `SparseGoodStep.lean`.

## Every fixed step recurs

Fix an eligible representation n=p+F[s]+F[t]², a positive step d and any cutoff B. There are k>B and b>s for which n+kd=p+F[b]+F[t]², with the same p and t and an eligible pair (b,t). Choose b far out in the class of s modulo a Fibonacci period for 2d. Then F[b] has the original parity and the original residue modulo d. It may be taken larger than F[s]+Bd. In particular, on every fixed progression starting at 5 the odd prime 3 is reused arbitrarily far out. The source is `SharedRecurrence.lean`.

The time to the first possible collision has a uniform upper bound in terms of d. For q²>d, take the q² shifts in the rectangle s=3i+2, t=3q+j+2 for 0≤i,j<q. The linear Fibonacci numbers in these shifts are odd. Since s<t, each shift lies between F[t]² inclusive and F[t+1]² exclusive. Different square indices therefore have disjoint ranges, and the linear Fibonacci numbers for the same square index are distinct. By pigeonhole two of these shifts have an attained positive difference kd divisible by d and smaller than F[4q+2]². Thus any d which works for all lengths up to L≥2^(8q+4) satisfies d≥q². The source is `ProgressionLower.lean`.

## A single infinite set of pairwise separated offsets

Start with the empty set. Given a finite set A of n offsets already chosen, choose an additional offset x between 0 and H(n), where k is the least integer with n+1≤2^k, j=3(192+k), and H(n)=452(n+1)j^4. For a prior offset a, the bad possibilities for x are a itself, a+d, or a−d for an attained positive distance d≤H(n). The horizon H is monotone. Each prior offset is at most the current H, so its difference from every current candidate is at most H. This justifies counting only the truncated difference set even when new offsets are selected out of order.

At this scale H<2^j. The number of attained differences at most H is ≤225j^4. The union of the forbidden positions for all n previous offsets therefore has at most n(1+450j^4) elements, strictly fewer than H+1. The construction always extends. Take the union of all stages. Every pair lies in a common finite stage, which proves separation of the entire infinite set. Stage n already has n distinct elements ≤H(n). Consequently the nth smallest element of the union satisfies the displayed bound. The choice order need not be the numerical order. For any translate of this set, two distinct inputs cannot share a summand p in any eligible representations. The source is `InfiniteOffsets.lean`.

## A necessary bound for every such infinite set

If A contains separated offsets up to H, add the q² distinct shifts from the same rectangle to each element of A. All resulting sums are different. Equality for two different offsets would make their difference attained, and equality at a fixed offset would contradict the distinctness of the rectangle. Every sum is a natural number strictly below H+F[4q+2]². Hence |A|q²≤H+F[4q+2]². In particular |A|q²≤2H whenever 2^(8q+4)≤H. On dyadic intervals this bounds the count by O(H/(log H)²). An infinite set with the required disjointness therefore needs nth offset at least of order n(log n)², while the explicit construction gives order n(log n)^4. Both estimates concern spacing constraints, without assumptions about eventual representation of every integer.

The supplied proofs are research modules. Their exact pinned checker status is recorded separately from the already verified least missing distance of 98.
