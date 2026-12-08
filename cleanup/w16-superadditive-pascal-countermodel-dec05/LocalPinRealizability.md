# Real graphs satisfying almost all local pin-cap inequalities of the oscillating model

Independent continuation of Combined.md, CoupledMoment.md and RecursiveCensus.md. No claim of a new upper/lower bound on the genuine Ramsey numbers, or of a full proof of Erdős 77.

## Statement

Fix the strip width M of the combined countermodel. Use its shifted array W(x,y)=U(x+1,y+1)-1, N=W(n,n), c=7/4, D=M-1, and g from Combined.md. For every fixed real C>3/(2 log c), put r=ceil(C log n). For every sufficiently large n there is an actual red-blue coloring of the complete graph on N vertices satisfying:

* For **every** pair of disjoint pin sets S,T (not merely red/blue cliques), with s=|S|, t=|T|, 1<=s+t, and max(s,t)<=n-r, the number of vertices outside S∪T red-adjacent to all S and blue-adjacent to all T is at most W(n-s,n-t).
* The coloring contains a red clique of size n+1. In particular it is NOT a (n+1,n+1)-avoider.

Thus even the simultaneous, graph-realizable common-neighborhood bounds for all pin pairs up to a logarithmic boundary layer do not logically enforce the forbidden-clique property. The sizes N of these examples have the oscillating diagonal rates already established for the array. They are not true Ramsey-critical sizes. The assertion concerns necessary local conditions with the surrogate thresholds, not the true threshold or the value of its limit.

## Proof

For fixed disjoint pins S,T, let m=s+t and B=W(n-s,n-t). In an independent fair-edge coloring, the number X of simultaneous common neighbors outside S∪T has the binomial law Bin(N-m,2^(-m)): the m queried edges for each eligible vertex are independent, and the queried edge sets are disjoint across eligible vertices. Its mean μ is at most N*2^(-m).

We use exactly the two array estimates established in Combined.md: V<=W<=H with H(x,y)=(xy)^D c^g(min(x,y)), and, uniformly for x,y<=n with x-1,y>=3n/4, W(x,y)<=1.95 W(x-1,y) for all sufficiently large n (by the proof's stronger 1.9+o(1) estimate), with the transposed inequality. Also W(x,y)>=c^g(min(x,y))/2 for positive x,y (using W>=xy and the ceiling term); g has increments 0 or 1 and g(j)>=(2/3)j-O_M(1).

For m<=sqrt(n), iterate the unit estimate along any monotone path of m decrements from (n,n). All intermediate coordinates are at least n-sqrt(n)>=3n/4 eventually. Therefore B>=N/(1.95)^m and

    μ/B <= (1.95/2)^m <= 39/40.

Furthermore B>=N/(1.95)^sqrt(n)=exp(Theta(n)), uniformly in this range. With a=79/80, the exponential Markov estimate for the binomial gives

    P[X>=aB] <= exp(-γ B),
    γ = (79/80) log(79/78) - 1/80 > 0.

Indeed set u=log(79/78); E exp(uX) <= exp(μ(exp(u)-1)) <= exp(B/80). Positivity follows from log(1+x)>x/(1+x) for x>0. The inequality concerns a real threshold and requires no rounding assumption.

For m>sqrt(n), use the polynomial envelope and the unit increments of g to get

    μ/B <= 2 n^(2D) c^max(s,t) / 2^m
         <= 2 n^(2D) (c/2)^m.

Write λ=log(2/c)>0. The logarithmic polynomial overhead is at most λ m/2 for every m>sqrt(n) once n is large. Thus μ/B<=exp(-λ m/2). Take h=ceil(B/2). Counting all h-subsets of successful trials gives P[X>=h] <= μ^h/h! <= (e μ/h)^h; if h exceeds the number of trials the event is empty. For large n,

    P[X>=ceil(B/2)] <= exp(-λ m B/8),

since 1+log 2 - λ m/2 <= -λ m/4 and h>=B/2.

In both cases B has a uniform lower bound: from n-max(s,t)>=r and g(j)>=(2/3)j-O_M(1),

    B >= K_M c^((2/3)r) >= K_M n^((2/3) C log c).

The exponent is strictly larger than 1 by the assumption on C; hence B/n tends to infinity uniformly. For each pair of sizes s,t there are at most N^m disjoint ordered pin pairs. In the small-m range, the union bound over at most (n+1)^2 N^(2n) pairs tends to zero because B is exponentially large and log N=Theta(n). In the large-m range, N^m exp(-λ m B/8)<=exp(-m n) eventually, since B/n tends uniformly to infinity and log N=O(n). Summing over at most (n+1)^2 size pairs also tends to zero. There exists a coloring simultaneously satisfying X<aB for all small-m pins and X<B/2 (since X<ceil(B/2)) for all large-m pins.

Choose any P of n+1 vertices; this is possible since N is exponential. Change all internal edges of P to red. For every disjoint pin pair, the common-neighbor membership of each vertex outside P is unchanged, since no edge incident to that vertex changes. Any new common neighbor is in P\(S∪T), so the new count is at most the old count plus |P\(S∪T)|. In fact if S∩P is empty or T∩P is nonempty, there is no increase at all: in the first case no red constraint can become newly satisfied and the blue constraints can only be lost; in the second case every eligible vertex in P fails its blue constraint to a pin in T∩P after planting. In all cases the increase is at most n+1. The uniform B/n→∞ ensures n+1<=B/80 for sufficiently large n, so both strict probability thresholds leave enough slack. The altered coloring therefore satisfies every claimed local bound and contains the planted K_(n+1). This completes the written proof.

## Exact finite perturbation check and scope

PlantPins.lean states the deterministic planting argument, symmetry, looplessness, clique property, exact support of new common neighbors, cardinal budget and both nonincrease cases. It is a candidate for the pinned helper checker, not a proof of the probabilistic existence theorem in Lean. The exhaustive companion script checks every undirected simple red graph, planted set, and ordered disjoint pair of pin sets on orders 1 through 5, including empty pins. It tests 8,047,374 triples, 457,950 strict increases and 277,122 nonzero tight cardinal budgets. The exact strengthened subset bound is sharp: take an empty red graph, a nontrivial P, one red pin in P and no blue pins.

This closes the local-realizability objection to the numerical countermodel only up to the stated logarithmic boundary. The genuine clique-freeness assumption, the census of actual maximum-order avoiding graphs and the last O(log n) pin levels are not recovered. A separated-scale argument using them remains a plausible path. No full proof or upstream filing is claimed.
