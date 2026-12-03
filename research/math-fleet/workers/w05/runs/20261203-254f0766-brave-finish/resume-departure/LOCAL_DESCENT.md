# Local phase descent and a fixed-weight counting inequality

Paper arguments for mo-489584. These do not complete the characterization. Not Lean-checked.

Let B=2^k, let A=B+r be the first nonbinary coin, and suppose the only coins below A are the powers of two through B. Work in the original infinite uniquely optimal system. Use f(n), R(n), and the single-step theorem from RANK_STEP.md. All amounts tested for their center structure are <2A.

## A fractional bit gives a lower height or a finer dyadic grid

Assume Q=2^v, h≥1, Q2^h≤B and f(N+tQ)≤h for all t≥0. Pick n=N+tQ<2A. Suppose R(n) contains a nonbinary coin a and a binary digit p<Q. Since n<2A there is only one nonbinary coin, with multiplicity one. Its residual n−a<A has only binary coins, each strictly below B appearing at most once and B at most once, by carrying. Split R(n) into the fixed base U consisting of a and, if present, B, together with a set E of binary powers <B. Write b=|U|, so b is 1 or 2. Then p belongs to E and b+|E|≤h.

Adjoin the smallest h+1−b−|E| powers in Q,2Q,4Q,… absent from E, forming F. It is nonempty, and the last of them is at most 2^{h−1}Q because E needs fewer than h occupied positions before selecting the missing ones. In fact E contains a fractional bit, so at most |E|−1 of its members occupy eligible positions. By Q2^h≤B all F members are <B. Now M=U together with E and F is a multiset of length h+1. Its value n+sum F lies on the given rank-≤h ray, hence M fails to be shortest.

Delete least digits from the set E∪F, retaining U, until the candidate becomes optimal for the first time; U is optimal by deletion from R(n), so this process terminates. Take the last failed candidate U+D immediately before success, let D have minimum Q', and put h'=b+|D|−1. Then h'≤h and f(sum(U+D))≤h'. Its predecessor obtained by deleting Q' has unique optimum U together with D outside Q', of length h', omitting Q'. At least one added bit from F survives in D, since all submultisets of R(n) are optimal.

Set Δ=h−h', the number of deleted digits preceding Q'. If Q'<Q then 2^{h'}Q'≤2^{h−1}Q. If Q'≥Q, all grid powers Q,2Q,…,Q'/2 belong to the deleted part, because some F digit ≥Q' survives and F fills the least missing grid positions. At least one original fractional bit was also deleted. Thus log₂(Q'/Q)+1≤Δ, and again

    2^{h'}Q' ≤ 2^{h−1}Q.

This scale bound, independently identified by the review worker, ensures all powers up to 2^{h'}Q' are available and the predecessor value is ≥a≥B≥2^{h'}Q'. RANK_STEP applies, supplying a whole Q'-progression of rank ≤h' starting at N'=sum(U+D). In particular N'≤n+(2^h−1)Q. If h'=h, Q'<Q necessarily. This proves genuine descent in the lexicographically ordered pair (h,v), with a geometric decrease of 2^hQ even if the raw step increases. N' need not be ≥n. Retaining the new start in a sufficiently roomy interval below 2A for a complete series of tests is a separate requirement.

## Fixed-weight list inequality for aligned centers

Fix an interval of T successive Q-grid points n<2A on such a ray. Suppose each representation that uses a nonbinary coin has no fractional digit below Q. Its center C=a must then satisfy a≡N mod Q (B is Q-divisible). Let s=log₂(B/Q). Since the binary residual n−a<A<2B may contain B once, each aligned center accounts for at most 2V(s,h−1) grid totals, where V(s,j)=sum_{i=0}^{min(j,s)} binomial(s,i). Payments made solely of powers through B give at most 4V(s,h) exceptional grid totals (n<2A<4B and the digits below Q are fixed in this grid). Consequently, if K denotes the number of aligned nonbinary centers involved, then

    T ≤ 4V(s,h) + 2K V(s,h−1).

Also K(K−1)≤4 floor((2A−A)/Q) by the old positive-difference multiplicity bound: all K centers are congruent mod Q and lie in [A,2A). In particular K=O(2^{s/2}). This can contradict full or polynomially shortened coverage windows when h/s is small.

For integers 1≤m≤s and h≤r₁≤m, select a family F of distinct r₁-element masks of the eligible positions Q,2Q,…,2^{m−1}Q. Count every pair (C,U) of an involved center C and a mask U in F at its target y=C+sum U. The targets lie in a single grid in [A,2A+B), thus occupy at most 4·2^s+1 possible integer positions. At a fixed y the masks are distinct, since the same mask determines its center. If there are M of them, the sum of pairwise intersections is at least

    (M²r₁²/m−Mr₁)/2.

This is Cauchy–Schwarz applied to the numbers of masks containing each of the m positions. Hence either there exist masks U,V with intersection size exceeding r₁−h, or, whenever h−r₁+r₁²/m>0,

    M ≤ h/(h−r₁+r₁²/m).

In the first case cancellation gives a pair of distinct representations C+(U outside V) and C'+(V outside U), with equal cardinalities 1+d and d=r₁−|U∩V|<h. At least one (in fact both) fails to be optimal. Delete least digits from that failed side, as above, until its predecessor is optimal. This yields via RANK_STEP a whole ray at height h'≤d<h. The new start is at most y≤max C+(2^m−1)Q. All surviving bits are <B, ensuring 2^{h'}Q'≤B for its minimum bit Q'. Since the centers are actual nonbinary denominations there is no issue from carrying a B in this construction.

More generally, if many pairs occupy the same y, Cauchy–Schwarz supplies an intersection at least (Mr₁²/m−r₁)/(M−1), which can force a much larger height decrement. The two inequalities can be combined with K|F| incidences to force the intersecting-mask alternative. A cyclic rotation argument allows restricting to masks with every terminal block of l most significant positions having occupancy ≤r₁ l/m, at a cost of at most a factor m in family size: rotate each word of total centered sum zero to put its partial sums on one side of zero, reading from most significant digit to least, using increments 1−r₁/m or −r₁/m. Every cyclic orbit contributes at least one admissible word.

## Quantifier barrier

The height bound must apply to the finite one-high window being counted. An eventual rank bound obtained for a grid whose start lies beyond 2A is insufficient. A completed argument needs a choice of T,m,r₁ and a verified travel budget through all transfers, including the case of small s but arbitrarily large v. A shell estimate based on dimension m while bounding ordinary coverage in dimension s incurs the loss from the s−m discarded positions. A heuristic asymptotic gain does not by itself cover all heights or all dyadic phases. No uniform iteration or exhaustive small-parameter certificate is asserted here.
