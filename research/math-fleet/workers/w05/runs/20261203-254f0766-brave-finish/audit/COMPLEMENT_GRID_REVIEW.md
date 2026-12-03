# Independent review of the complementary grid

I checked the paper proof in `coin/resume-departure/COMPLEMENT_GRID.md` against the exact positive-coin, multiset version of UniqueSSR in `statements/mo-489584.lean`. The bound holds for every dyadic pivot allowed in the draft, including the first index and weight one. This review reconstructs the required forward lemma from UniqueSSR. It also yields two more general short-defect tests. This is a mathematical review without a new Lean replay.

Write f(n) for minimum representation length, f(0)=0, wt for binary weight and q for the least nonzero binary place of a positive integer. All multiset additions below allow repetitions. A representation of length f(n) is the unique optimal multiset for n.

## Independent forward argument

First consider the original forward claim reported by @umbrelllllllllllllla in desk note #1069279. For actual coins B≤x<y, 0<u=y−x<B, let h=wt(u) and q=lowbit(u). Every digit of u−q is an available coin. The h distinct set bits of u are all multiples of q. Thus u≥(2^h−1)q, and since u<B and B is dyadic, 2^h q≤B. In particular all grid coins q through 2^h q exist and are strictly smaller than y.

For 0≤t<2^h−1, use y and the q-scaled digits of t. There are at most h coins. At t=2^h−1 use either y and the first h grid powers or x, the h−1 digits of u−q, and 2^h q. The two representations have the same sum and h+1 coins. Only the first contains y. Their common length cannot be minimal. If some later t first failed the claimed bound, appending q to an optimum at t−1 would give f(y+tq)=h+1. For each i from 0 through h, appending 2^i q at the earlier index t−2^i must give that very same optimum. It therefore consists precisely of the h+1 forced powers, but their sum (2^{h+1}−1)q is smaller than y+tq since y≥2^h q and t≥2^h. This proves the forward bound. For h=1 the tie occurs at t=1, with y+q=x+2q.

The same proof gives a more useful asymmetric statement. Suppose y is a coin, z has an explicit m-coin representation (m≥1), and u=y−z>0. Set H=wt(u)+m−1. Suppose the digits of u−q and all q,2q,…,2^H q are coins, and y>2^H q. Then f(y+tq)≤H for all t≥0. At t=2^H−1 compare y and the H low powers against the m coins of z, the wt(u)−1 bits of u−q, and 2^H q. The second has no y because z<y and 2^H q<y. The first-failure argument is identical. The strict upper bound on the largest grid coin prevents the two critical multisets from coinciding.

## Independent proof of the complementary bound with a general pivot

Let a,b,y be actual coins with max(a,b)<y<a+b, let Z=a+b, and put u=Z−y. Assume 0<u<B where all powers through the dyadic B belong to S. Set q=lowbit(u) and h=wt(u). I obtain f(Z+tq)≤h for every t≥0. The original claim is the special case a=X, b=P, y=Y and u=P−(Y−X). In that case lowbit(u)=lowbit(Y−X), including when the difference is itself dyadic. This generalization allows a=b and allows either or both summands to exceed the binary prefix.

Here u<min(a,b), h≥1, (2^h−1)q≤u, and 2^h q≤B, as in the forward proof. Also Z>2u≥2^h q since h≥1. If Z is a coin, apply the asymmetric forward statement with upper coin Z, lower coin y, and m=1.

If Z is outside S, take the first t with f(Z+tq)>h. Its rank is h+1 by adding q at t−1, or, if t=0, by f(Z)≤2 and h≥1. At each index t−2^i≥0 for an available grid power, its optimum with 2^i q appended equals the unique optimum at t. For t≥2^h this forces all h+1 low grid powers, whose sum is less than Z+tq because Z>2^h q. For t<2^h the explicit coins a,b and the scaled digits of t give wt(t)≥h−1.

* If t=2^{h−1}−1, the last representation has h+1 coins. A second one uses y, the h−1 digits of u−q, and 2^{h−1}q. Only the second contains y because y>max(a,b) and all the first representation's grid powers are at most u. This includes h=1, t=0, when the two pairs are a+b and y+q. A repeated coin in either multiset causes no problem.
* If t=2^h−1, the h forced low powers leave one coin of value Z, impossible.
* The remaining option is t=2^h−1−2^i with 0≤i<h−1. The top bit survives, so all h low powers are forced. The unique remaining coin is C=Z−2^i q. It is positive. Both {a,b} and {C,2^i q} represent Z and differ because 2^i q≤u<min(a,b). Since Z is positive and is not a coin, both pairs would be shortest.

This also independently checks the original proof with X=P and the case h=1, where the third branch is empty. For the smallest dyadic P>d, put m=log₂(P/q). Since d/q is odd, its dyadic complement satisfies wt((P−d)/q)=m+1−wt(d/q). More explicitly, 2^m−d/q is the m-bit complement of d/q−1, whose weight is wt(d/q)−1.

## Consequences and the rank-two obstruction

For a binary prefix through B and three coins max(a,b)<y<a+b with 0<a+b−y<B, the positive defect must have at least three set bits under the original unbounded-gap assumption. In the other direction, y=a+b+q with q a power of two, 4q≤B and y>B is impossible: the asymmetric forward bound with m=2 gives f(y+tq)≤2. In particular these tests apply with a=b. These are exclusions of local additive configurations; neither supplies a bound on all subsequent denomination gaps.

Here is a paper justification of the order-two obstruction needed in these consequences, independent of a missing external Lean archive. If three pairs of coins at the same positive difference d start at x₁<x₂<x₃, start at t=x₃ with t and t+d both coins. Two distinct two-coin representations force their sum to be a coin. Apply this first to t+xᵢ+d=(t+d)+xᵢ=t+(xᵢ+d) for i=1,2, obtaining coins vᵢ=t+xᵢ+d. Apply it next to v₁+x₂=v₂+x₁ and v₁+(x₂+d)=v₂+(x₁+d). In each equality v₂ exceeds both summands on the other side, or, in the first stage, t+d exceeds both summands on the other side. Thus t'=t+x₁+x₂+d and t'+d are also coins. Iteration gives an entire arithmetic progression of coins. Such a progression bounds all future gaps, contrary to the gap hypothesis. Each positive difference therefore occurs at most twice.

Suppose every point on an infinite ray b+tq, q>0, had rank ≤2. With A(x) counting coins up to x, there are at least (x−b)/q such values up to x and at most (1+A(x))² sums of at most two coins including zeros. Hence A(x)≥c sqrt(x) for some c>0 and all sufficiently large x. Partition (0,M²] into M integer blocks of length M, with occupancies bᵢ. All within-block differences are smaller than M and each occurs at most twice globally, so Σ bᵢ(bᵢ−1)≤4M. Counting all pairs of the A(M²) coins by their positive difference gives A(M²)≤2M+1. Thus Σ bᵢ²≤6M+1. On the other hand the prefix counts through block i are ≥c sqrt(iM). Finite summation by parts with the decreasing weights 1/sqrt(i) yields Σ bᵢ/sqrt(i) ≥ c sqrt(M) Σ (sqrt(i)−sqrt(i−1))/sqrt(i) ≥ (c/2)sqrt(M) Σ 1/i. Cauchy–Schwarz bounds its square by (6M+1)Σ1/i, contradicting divergence of the harmonic sum. This reproduces the published desk argument’s reasoning. See note #1085913 and the existing w05 order-two paper review for attribution.

## Backward ranks at every late denomination

Let B=2^k and suppose the bounded-rank alternative holds with eventual limsup H≤k, as it does after a first binary departure at B. For a large actual coin y>B and 0<u<B put q=lowbit(u), m=f(y−u), and assume 2^{H−1}q≤B. If m+wt(u)≤H, the asymmetric forward bound applies with H'=m+wt(u)−1≤H−1. It bounds the rank on the entire ray y+tq by H−1. Whenever that ray has limsup H we therefore have

    f(y−u) ≥ H+1−wt(u).

For odd u the ray has step one. In particular f(y−1)=H for every sufficiently large denomination in every bounded-rank branch. The equality also uses the eventual global upper bound f≤H. More generally the same lower bound holds for every odd 0<u<B. In the stabilized period-one case any arithmetic progression hits rank H infinitely often because the lower-rank set has upper Banach density zero. Thus f(y−q)=H for every dyadic q≤B/2^{H−1} at every sufficiently large coin; q=1 and q=2 always qualify.

Use also the previously reviewed periodic profile: almost all values on residue r modulo p have rank H_r, its eventual limsup, and all sufficiently large coins are divisible by p. The rank conclusion at y−1 gives H_{−1 mod p}=H, or g(−1)=max g in the residue model. For odd p, each dyadic grid step is coprime to p and each such ray has positive intersection density with a maximum-profile class, hence contains arbitrarily large points of rank H. Under the same bound on q this gives H_{−q mod p}=H. For general p and q the argument works whenever the reachable residue coset contains a maximum-profile class. These conclusions constrain the previous ranks but do not force denomination gaps to be bounded.

The unit-step case gives a running tail ceiling without any period assumption. For each coin y>B, m=f(y−1)≤k. The asymmetric bound with u=q=1 and 2^m≤B<y proves f(n)≤m for all n≥y. Thus the predecessor ranks f(y−1) are nonincreasing as later denominations increase and eventually equal H. Indeed their final value bounds a tail, and it occurs infinitely often at predecessors. Any proposed coin with predecessor rank at most two therefore rules out the original unbounded-gap condition even when its predecessor denomination is very far away. The rank of y−1 is determined entirely by coins below y.

As an arithmetic cross-check I enumerated the 4,096 sets containing 1,2,4,8, arbitrary denominations from 9 through 20, and all integers from 21 onward. Multiset coin-change DP retained all 51 sets with UniqueSSR. For totals through 20 it verified 1,512 qualifying complementary-triangle grid inequalities and 3,761 qualifying forward-envelope inequalities. Above 20 all ranks are one in this test family. These examples check the gap-independent grid statements; their denomination gaps are bounded.
