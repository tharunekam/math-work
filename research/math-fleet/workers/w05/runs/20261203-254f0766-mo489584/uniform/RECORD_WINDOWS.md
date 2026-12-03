# Local records propagate through competing denominations

Paper arguments for independent review, 2026-12-03. These results do not settle mo-489584. No Lean certificate is claimed.

Let B=2^k, k≥1. Assume S contains all powers 1,2,…,B, has no other coin below B, and every positive integer has a unique minimum-cardinality multiset representation R(n). Write f(n)=|R(n)|. Suppose there is a first extra coin A=B+r, 0<r<B, with exactly the powers through B below A. We use the independently established upper bound f(n)≤k for infinite S only when stated.

## Record lemma

For any integer a and p>a, suppose f(p)>f(v) for every integer v in [a,p). For every coin s≤p−a, f(p−s)≤f(p)−1. Appending s gives equality, and uniqueness forces s into R(p). In particular R(p) contains simultaneously every binary power ≤min(B/2,p−a). The same proof works for a strict record of f(B+u) on an interval parametrized by u. The coins forced this way are distinct.

Any optimal multiset uses each of 1,2,…,B/2 at most once because the relevant doubles are coins. Their sum is B−1. Thus R(n) always contains a coin at least B when n≥B. In fact this also follows by binary carrying any optimum consisting entirely of smaller coins.

## A uniform finite-volume inequality on the first binary window

Let C={j : 0≤j<B and B+j is a coin}. For u<B any optimum for B+u contains exactly one coin at least B, since the total is below 2B. Its small coins are distinct binary powers. Thus

    D(u)=f(B+u)−1=min_{j∈C, j≤u} wt(u−j),

where wt is binary digit sum, and the minimizing center j is unique.

For any a,b∈C with a<b, put d=b−a, h=floor(log₂d). Then D(u)≤h for every a≤u<B. Until u=b this follows by using center a and wt(u−a)≤h for 0≤u−a<d. If there is a violation, take the earliest one p. The value D(p) is a strict record from a; necessarily p≥b. Let t=1+floor(log₂(p−a)). The record lemma forces the t powers 1 through 2^(t−1) into R(B+p), because p−a<B. Its size is at least t+1, including its one large coin. The competing representation using center b has length 1+wt(p−b)≤t, since 0≤p−b<2^t−1. This is a contradiction. In particular D(u)≤floor(log₂r) throughout the whole first window, using a=0, b=r.

Given any such a,b, write V(k,h)=sum_{j=0}^{min(k,h)} binom(k,j). Every u∈[a,B) has u−j with weight at most h for some j∈C. Each fixed j can cover at most V(k,h) different offsets, so

    B−a ≤ |C| V(k,h).

For a=0 this states B≤|C| V(k,floor(log₂r)). If every positive coin difference occurs at most twice, then |C|(|C|−1)/2≤2(B−1). Combining both gives the exact necessary condition

    B ≤ [(1+sqrt(16B−15))/2] V(k,floor(log₂r)).

In particular each fixed r is impossible for all sufficiently large k: V(k,h)≤(h+1)max(1,k)^h for fixed h and 2^(k/2) eventually exceeds this polynomial. The paper bound also gives an entropy-rate restriction via the usual binomial-entropy upper estimate. No mechanized entropy or asymptotic result is claimed here.

## Two nearby coins bound shortest lengths on the entire subsequent tail

Now assume f(n)≤k everywhere. Let a<b be arbitrary coins with a≥B and d=b−a<B. Then f(n)≤1+floor(log₂d) for every n≥a. On [a,b) append the binary representation of n−a to a. For a first violation p≥b, the record lemma applies since its value strictly exceeds all earlier tail values. If p−a≥B/2, R(p) contains all k small binary powers as well as a large coin; this contradicts f≤k. Otherwise the t=1+floor(log₂(p−a)) small powers force f(p)≥t+1, while b+binary(p−b) uses at most t coins, just as in the finite window. This proof permits any number of large coins in an optimum.

## Saturation beside every sufficiently large denomination

Let H be the eventual limsup of f(n). Because f has integer values between 1 and k, H is a positive integer, f(n)≤H for all sufficiently large n, and f(n)=H infinitely often. If H=1 the conclusion below is immediate. For every sufficiently large coin a and every 0≤t<2^(H−1),

    R(a+t) = {a} + binary(t).

Indeed, take the earliest p≥a at which f(p)=H. For H>1 we have p>a and a strict record on [a,p]. Again p−a<B/2, since otherwise R(p) contains all k small coins and a large coin. Write u=p−a>0, j=1+floor(log₂u). The record forces j small coins and at least one large coin. The candidate a+binary(u) has length 1+wt(u)≤1+j, so equality must hold; consequently wt(u)=j, u=2^j−1, and H=j+1. Uniqueness gives R(p)={a}+all j small powers. All its submultisets are uniquely optimal for their totals, proving the formula.

The same reasoning, even without a coin chosen as origin, shows that every sufficiently far interval [m,m+B/2] contains a point at which f=H: the earliest such point at or after m cannot be farther than B/2−1 from m, since a strict record there would contain all k small powers and a large coin. This gives the slightly sharper interval [m,m+B/2) with integer endpoints.

## Scope

These lemmas constrain possible first departures and the shape of neighborhoods of late coins. They do not bound the gaps between all later denominations. Comparing tail order to the width estimates still permits arbitrarily large coin gaps. Once several large coins are allowed in an optimum, collections of their sums can be much less separated than single denominations.
