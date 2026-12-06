# Random-flat threshold and uniform obstruction to random dimension-raising

Research continuation of exact joint-rank audit c9e0b54a730eca603a16719bcda5e1ff75a5ff45 (receipt 29bfabdd4a83498c2fb3ba4c2f950832a718a8ec). All statements concern binary translation-invariant direction templates and their one-coordinate graph lifts, not unrestricted 3-uniform Ramsey numbers. Standard second moment, union bound, and greedy packing methods; no external originality or prize credit claim.

## 1. Random old template: sharp leading-order flat threshold

Let V=F_2^m, give each 2-dimensional linear subspace an independent fair bit, and assign a triple the bit of its difference plane. Call a set compatible when all its tetrahedra have even parity. Translation makes compatibility of an affine flat equivalent to compatibility of its direction H. For d>=3 define

D(d) = ((2^d-1)(2^d-2))/6 - (2^d-1-d),
G(d) = (2^d-1)(2^d-2)/2.

Set D(0)=D(1)=D(2)=0. For a d-space H the good line-label vectors are exactly t(<x,y>)=f(x)+f(y)+f(x+y) with f(0)=0. Indeed extend t(x,y) by zero for dependent pairs; even tetrahedra on 0,x,y,z yield the cocycle identity on replacing z by x+y+z. The resulting symmetric normalized cocycle with zero diagonal defines an elementary abelian group extension F_2 x H; split the linear projection by lifting a basis of H to obtain f. Conversely these coboundaries give even tetrahedra by cancellation. Kernel of f->t is the d-dimensional space of linear forms. This proves probability 2^(-D(d)). Restriction of good labels to a subspace is surjective by extending f arbitrarily.

If H,K meet in dimension h, then the joint constraint row spaces intersect exactly in the row space on H intersection K: their supports meet only on lines of that intersection, and a row supported there annihilates all good labels on the intersection iff it annihilates their extensions on H. Thus joint probability is 2^(-2D(d)+D(h)), not an independence approximation.

Let X count good d-spaces. E X = [m d]_2 2^(-D(d)). For independent uniform H,K, Var(X)/(E X)^2 = E[2^D(h)-1]. The Gaussian product formula gives 2^(d(m-d)) <= [m d]_2 <= 4*2^(d(m-d)); the factor 4 follows from product_{j>=1}(1-2^-j)>1/4 (first two factors 3/8, remaining product >=1-sum_{j>=3}2^-j=3/4). For h>=1, union bound over h-spaces of H and the exact probability a given h-space lies in K give

P(dim(H intersection K)=h) <= 16*2^(-h(m-2d+h)).

Here [d h]_2 <=4*2^(h(d-h)) and [m-h d-h]_2/[m d]_2 <=4*2^(-h(m-d)). Also D(d+1)-D(d)=G(d), increasing in d. Hence D(h)/h <= D(d)/d for 1<=h<=d by averaging the nondecreasing increments. Write lambda=m-2d-D(d)/d. If lambda>0,

P(X=0) <= Var(X)/(E X)^2 <= 16*sum_{h=3}^d 2^(-h lambda) <= 16*2^(-3lambda)/(1-2^-lambda).

Conversely if m<=d+D(d)/d-lambda, lambda>0, then P(X>0)<=4*2^(-d lambda). Thus as d grows the leading threshold for a compatible affine flat of size 2^d is m~4^d/(6d); this remains true with any fixed relative margin. At m/k² unbounded for k=2^d, random direction templates already have compatible k-flats with probability tending to one. Compatibility is the intermediate obstruction relevant to pair-switch methods; it is not by itself a monochromatic clique in an arbitrary coloring.

## 2. Fixed old template: disjoint shifts and exact failure probability

For any old template, let A be an internally compatible set of a vertices. Put S=A+A (q=|S|) and let D_A be the image-edge graph for split A,A, with E_A edges. For split A,A+s, the old labels on each half are unchanged, and the image graph is D_A translated by s. The exact collision-grid law (../collision-grid/EXACT_COLLISION_LAW.md) gives success probability p=2^(-E_A+q-1). This remains valid with collisions and with arbitrary old template outside A.

Greedily choose translates S+s pairwise disjoint. Each chosen shift forbids at most |S+S|<=q² shifts (including itself), so there are at least ceil(2^m/|S+S|) shifts. Distinct translated image graphs use disjoint independent fair bits of the new graph. Hence the probability that NONE of the split sets A union (A+s in the new half) is compatible is at most

(1-p)^ceil(2^m/|S+S|) <= exp(-2^(m-E_A+q-1)/|S+S|).

If A is a d-space, S=A, E_A=binom(2^d,2), and translates partition V: this failure probability is at most exp(-2^(m-d-G(d))). Each successful split is an actual affine (d+1)-flat in V x F_2. The proof does not count overlapping trials as independent.

## 3. Uniformity over adaptive old templates

For a fixed A the success events depend only on its internal old triple signs. A compatible sign pattern is determined by triangle values of a pair primitive on A (at most 2^binom(a-1,2) choices by normalizing at a vertex). Thus a union bound over all A of size a and all admissible *translation-invariant* internal signs gives the following uniform statement. Suppose q<=Q for the sets under consideration, and let R bound E_A-q+1 for them. With probability at least

1 - 2^(ma+binom(a-1,2)) * exp(-2^(m-R)/Q²),

a single fair random lift graph simultaneously doubles every such compatible A for EVERY old direction template, even one chosen after the graph is revealed. We only count admissible internal sign patterns, since the exact grid-law existence is specific to genuine translation-invariant patterns. No independence across different A or different sign patterns is used. One may take R=binom(Q-1,2) for Q>=2 because the image graph is simple and connected. More precisely use actual E_A, or the bound E_A<=a*binom(a,2)-binom(a,2): the image consists of a cliques A+x, x in A, and each of the binom(a,2) distinct unordered representations contributes a repeated occurrence of a center edge (if multiple representations give the same edge, its multiplicity is twice the representation count; subtracting at least that count remains valid).

In particular for fixed doubling K and Q<=Ka, m/a²->infinity forces the displayed failure probability to zero. The result also works for growing K when m-R dominates log_2(Q²(ma+binom(a-1,2))). For d-flats one can sharpen the union count to [m d]_2 * 2^(2^d-1-d) and the failure exponent to 2^(m-d-G(d)). Therefore a random graph with m>=G(d)+d+log_2(dm+2^d)+omega(1) almost surely doubles every compatible d-flat of every old template simultaneously. This is an obstruction to a universal random dimension-raising scheme and reduces the random-lift strategy to old templates without large low-doubling compatible subsets, or adversarial nonrandom graphs.

## 4. Scope

The graph-lift obstruction is not an upper bound on general R_3(k,k); a specifically engineered lift may defeat all these trials, and the existence of a suitable old low-doubling compatible subset is not established for arbitrary templates. Further work: study the absence of compatible low-doubling sets as a deterministic structural constraint, or derive a nonrandom choice of graph that avoids translated forbidden cut orbits. No stock checker run for root; analytic argument, executable checks of supporting exact formulas pending independently. Preserve W99 prior-art exclusions; no external filing.
