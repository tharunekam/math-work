# Averaged geodesics, maximum pairs, and consistent cube laws

## Status and purpose

This note separates three parameters that should not be conflated: edge
density, averaged short-geodesic survival, and the largest geodesic count
for a single antipodal pair. It proves a finite even-length comparison and
an invariant-law reformulation of the density problem. It does not prove a
half-rate theorem for the consistent laws, nor an equivalence between
edge density and maximum-antipodal-pair geodesic rate. The spectral and
compactness arguments are ordinary mathematics pending formalization.

## 1. Exact finite normalizations

Let n>=1 and let H be a spanning subgraph of Q_n, with edge density

    rho=|E(H)|/[n*2^(n-1)].

For0<=k<=n, choose a starting vertex uniformly from2^n vertices and then an
ordered k-tuple of distinct coordinate directions uniformly from(n)_k
possibilities. Let b_k(H) be the probability that all k resulting edges
are retained. Equivalently,

    b_k(H)=P_k(H)/[2^n*(n)_k],

where P_k counts oriented geodesics of length k over all starts. In
particular b_0=1 and b_1=rho. A path and its reversal are distinct oriented
paths in this normalization, so there is no missing factor2.

For a square-free graph in a k-cube, let M(k) be the largest number of
retained increasing paths between one antipodal pair, maximized over all
such graphs. Cube automorphisms allow the pair to be fixed as empty/full.

## 2. A finite even-length lower bound from density

For every even k with2<=k<=n,

    b_k(H)>=rho^k-binom(k,2)/n.                         (1)

No square-freeness assumption is needed for this inequality.

Let A be the real symmetric adjacency matrix of H and let
u=2^(-n/2)*1 be the unit constant vector. The number W_k of all retained
walks of length k, allowing repeated directions, is

    W_k=1^T A^k 1.

Take the spectral decomposition of A. The squared coordinates of u in an
orthonormal eigenbasis form a probability distribution on the real
eigenvalues. For even k, x->x^k is convex on the entire real line. Jensen
therefore gives

    W_k/2^n=u^T A^k u >=(u^T A u)^k=(rho*n)^k.           (2)

Each ambient cube walk from a fixed start corresponds to exactly one
length-k word of coordinate directions, chosen with replacement. Those
with all directions distinct number(n)_k, and those with repetition number
n^k-(n)_k. Thus at most

    2^n*[n^k-(n)_k]

retained walks can fail to be coordinate geodesics. Set
gamma_(n,k)=(n)_k/n^k. Equations (2) and the last count yield the stronger
exact estimate

    b_k(H)>=max(0,[rho^k-(1-gamma_(n,k))]/gamma_(n,k)).    (3)

For independent uniform coordinate choices, the probability of any
repeated pair of positions is at most binom(k,2)/n. Hence
1-gamma_(n,k)<=binom(k,2)/n. If the numerator in (3) is nonnegative,
division by gamma<=1 only increases it; if it is negative, b_k>=0 suffices.
This proves (1) with its stated simple error.

The evenness restriction is intentional: the displayed spectral-Jensen
proof does not directly establish the same step for odd k because x^k is
not convex on all real eigenvalues. Even lengths suffice for the route
comparisons below.

## 3. The maximum-pair bound is a sufficient upper envelope

A uniform start together with a uniform unordered k-set of coordinate
directions is a uniform k-face with a uniform start inside that face.
There are binom(n,k)*2^(n-k) faces and2^k possible starts per face, for the
same total2^n*binom(n,k) choices. Conditional on these choices, the k!
orders are uniform.

Therefore, if H is square-free, every restricted face is square-free and

    b_k(H)<=M(k)/k!.                                    (4)

Combining (1),(4), for even k<=n,

    rho^k<=M(k)/k!+binom(k,2)/n.                         (5)

Taking n to infinity with k fixed gives the usual implication from a
maximum-geodesic bound to an edge-density bound. It is an implication only:
the maximizing graph for one pair can be atypical under a uniform start,
and maximizing examples for different k need not be mutually consistent.
Consequently the assertion that M(k)/k! has exponential rate1/2 may be
strictly stronger than the original density conjecture; no proof or
counterexample to that stronger assertion is supplied here.

## 4. Limiting averaged parameters

Let rho_n be the maximum square-free edge density in Q_n. Restricting to
a uniformly random lower-dimensional face preserves expected edge density.
Thus rho_n is nonincreasing and has a limit rho_infinity.

For fixed k, define

    B_k(n)=max_{square-free H subset Q_n} b_k(H),  n>=k.

The same random-face restriction preserves the average of b_k, so B_k(n)
is nonincreasing in n. Its limit

    A_k=lim_{n->infinity} B_k(n)

exists. It satisfies

    rho_infinity^k<=A_k<=M(k)/k!  for even k.              (6)

In particular, it would suffice for the density conjecture to prove

    inf_{even k>=2} A_k^(1/k)<=1/2.                     (7)

This is a weaker sufficient target than the corresponding maximum-pair
assertion. It is not claimed to be a necessary reformulation of the density
conjecture. Indeed, knowing only A_1=rho_infinity<=1/2 does not by itself
give any exponential bound on A_k.

The limiting edge density is at least1/2: for example, retain an edge in
direction i when the number of present lower-indexed coordinates is even.
On a face in directions i<j, the two i-edges have the same status and the
two j-edges have opposite status, so every face has one or three retained
edges. The density is(n+1)/(2n), which tends to1/2. Thus the desired density
upper bound is equivalently rho_infinity=1/2.

## 5. Exact invariant-law reformulation

Let Q_infinity have vertices the finite subsets of the natural numbers,
with an edge for toggling one coordinate. This is a countable graph. An
invariant cube law is a probability distribution on its spanning edge
subgraphs invariant under

* every permutation of finitely many coordinate labels; and
* every translation S->S symmetric-difference T by a finite set T.

Assume the law is supported on square-free graphs. Invariance makes every
edge have the same retention probability rho. Then

    sup rho over such invariant square-free laws =rho_infinity.            (8)

Here are the compactness and consistency details.

### From finite extremizers to an invariant law

Choose a square-free extremizer H_n in each dimension. Randomize it by a
uniform coordinate permutation and a uniform coordinate translation. For
each fixed k<=n, restrict the resulting random graph to the face in its
first k coordinates with all others zero. This gives a law mu_(n,k) on the
finite collection of subgraphs of Q_k.

For fixed n these laws are compatible under restriction. They are also
invariant under all Q_k coordinate permutations and translations. A
diagonal subsequence n_j tending to infinity makes mu_(n_j,k) converge for
every fixed k, since each finite probability simplex is compact. Write
mu_k for the limit. Restriction is a linear map on these finite simplices,
so compatibility passes to the limit.

The consistent laws mu_k determine a probability law on the countably many
edges of Q_infinity, by the standard countable product extension theorem.
Every finite collection of edges is contained in some first-k-coordinate
cube, so these are all its finite marginals. A finite coordinate
permutation or finite translation acts inside a sufficiently large such
cube; invariance of mu_k therefore implies invariance of the full law.

Each finite four-cycle has probability zero of being fully retained,
because it is contained in one of the square-free finite marginals. There
are only countably many four-cycles, so the limiting law is square-free
almost surely. Every finite edge has marginal rho_n before taking the
limit, hence the limiting edge probability is rho_infinity.

### From an invariant law to finite density examples

Restrict an invariant square-free law of edge probability rho to Q_n.
Its expected number of retained edges is rho*n*2^(n-1). Every realization
is square-free, so averaging gives rho<=rho_n for every n. Hence
rho<=rho_infinity. This proves the converse inequality in (8).

Thus a density counterexample sequence exists exactly when such an
invariant consistent law has edge probability strictly above1/2. This is
an exact reformulation, not a structural classification of those laws.

## 6. Averaged paths in a consistent law

For an invariant law, the survival probability of the canonical path
empty,{1},{1,2},...,{1,...,k} equals the expected averaged b_k of every
large finite restriction. Applying (1) to those restrictions and averaging
gives, for even k,

    canonical-path survival >=rho^k.

The intermediate expectation of the kth power of finite edge density is
at least rho^k by Jensen, and the binom(k,2)/n error vanishes as n grows.

For each fixed k, compactness applied to finite maximizers of B_k(n) also
shows that A_k is the maximum canonical-path survival over invariant
square-free laws. The law attaining A_k may depend on k; no single
simultaneous maximizing law is asserted.

There is a further qualification, proved in
`INVARIANT_LAW_STRUCTURE_AND_LIMITS.md`: for each invariant law its
canonical probabilities b_k are the moments of one probability measure
on [-1,1]. The even-root sequence b_(2j)^(1/(2j)) is therefore
nondecreasing by Lp norm monotonicity. Taking maxima over laws preserves
this comparison, so A_(2j)^(1/(2j)) is also nondecreasing. In particular

    inf_{even k>=2} A_k^(1/k)=sqrt(A_2).

Thus sufficient condition (7) is exactly the second-moment target
A_2<=1/4. Since A_2 maximizes E[Theta(0)^2], where Theta is the limiting
root degree divided by dimension, that target imposes more than merely
the first-moment density bound. An all-law asymptotic average-path
half-rate theorem would also force A_2<=1/4 and all of the higher even
moment bounds. No equivalence between those stronger conclusions and
the original density conjecture is established here.

What remains missing is an upper bound of exponential base1/2 for the
relevant averaged survival probabilities. Consistency and invariance
alone have not been shown here to provide it. A proof for these laws could
avoid the stronger requirement of controlling every separately optimized
antipodal pair, but it still contains a substantial global step.

## 7. Approximation warning specific to this route

For uniform starts and coordinate orders, each step uses a uniformly
random ambient edge. If H and H' differ on an ambient edge fraction delta,
their averaged length-k survival probabilities differ by at most k*delta.
This is a useful absolute continuity statement. For one fixed start there
is no corresponding bound from a global edge fraction: removing its
incident retained edges can kill all its paths.

Neither observation allows an ordinary o(1) edge-edit approximation to
preserve an exponentially small full-path probability. A transfer of a
half-rate bound needs an adequately quantified path-measure comparison,
or a different argument that uses fixed short faces before taking limits.
