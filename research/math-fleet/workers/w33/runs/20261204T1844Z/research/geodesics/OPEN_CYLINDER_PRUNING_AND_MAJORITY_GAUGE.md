# Transverse open cylinders, sensitivity pruning, and an above-half construction

Let H be a C4-free subgraph of Q_n. For each coordinate i identify its edges with
the sites of Q_(n−1) obtained by omitting bit i. Write S_i for the open sites,
and p_i(F)=|F∩S_i|/|F| for the open fraction of a transverse coordinate subcube F.
The ambient edge density is ρ(H)=|E(H)|/(n 2^(n−1)).

For arbitrary C4-free graphs, the proposed implication from a fixed positive
density surplus to an almost-full open cylinder of codimension o(n) is
equivalent, when quantified over all fixed surpluses, to the conjectured
limiting density bound itself. Two explicit modifications below show the
reverse implication. The forward implication from the conjecture is vacuous.
Neither modification transfers the hypothetical input's exact global optimality.

There are also unconditional C4-free examples of density
1/2+Θ(n^(−1/2)) in which every direction, on every transverse face of
dimension at least ⌈5 log₂ n⌉, has open fraction 1/2+Θ(n^(−1/2)).
The uniform additive error around an explicit common value is at most 1/n.

## A pointwise inequality and a deterministic pruning operation

For an open i-edge at x define b_i(x) as the number of directions j≠i for
which the parallel i-edge one j-flip away is closed. Both endpoints of the
i-edge give the same b_i. For every set J of open directions at a vertex x,

    binom(|J|,2) ≤ Σ_(i∈J) |{j∈J : the parallel i-edge at x+e_j is closed}|
                 ≤ Σ_(i∈J) b_i(x).                                         (1)

Indeed, for each i,j∈J at least one of the two opposite edges must be closed.
In particular at most 2s+1 open directions at x can satisfy b_i(x)≤s.
The pointwise coefficient is sharp. In Q_(2s+1) retain every root edge.
Use a regular tournament on the coordinates to choose exactly one of the
two rank-one-to-rank-two edges in each root square, balancing the number
of missing parallel edges equally across the coordinates. Delete all
higher edges. The resulting graph is C4-free and all 2s+1 root edges have
b_i=s. A cyclic tournament on the residues modulo 2s+1 provides this
orientation by directing differences 1 through s forward.

Delete all open edges with b_i≤s, where 0≤s≤n−1 is an integer, and call
the resulting graph H'. Counting each deleted edge at its two endpoints gives

    ρ(H') ≥ ρ(H) − (2s+1)/n.                                                  (2)

Consider any i and any transverse F of codimension k≤s and dimension d=n−1−k.
Every surviving site in F had b_i≥s+1, with at most k of the corresponding
missing neighbors outside F. All those originally missing neighbors remain
missing. Count the ordered internal pairs from a surviving site to a missing
neighbor, first from the surviving side and then from the missing side. This gives

    (s+1−k)|F∩S'_i| ≤ d|F\S'_i|,
    p'_i(F) ≤ d/(d+s+1−k).                                                     (3)

An exactly positive certificate fixing k transverse bits implies b_i≤k at
each of its sites. Therefore the edges lying on at least one exactly full
codimension-≤k transverse face occupy at most (2k+1)/n of all cube edge slots.

If ρ(H_n)≥1/2+δ for some fixed δ>0 in unbounded dimensions, let
s=⌊δn/8⌋. For large n, (2) leaves density at least 1/2+δ/2. For every
sequence k_n=o(n), uniformly in the directions and faces of codimension
at most k_n, (3) gives

    limsup max p'_i(F) ≤ 1/(1+δ/8) < 1.                                        (4)

This proves the stated conditional obstruction deterministically.

## Independent thinning controls even logarithmic-dimensional cylinders

Alternatively delete each edge independently with a fixed probability q
strictly between 0 and δ/2. A transverse d-face has 2^d potential i-edges.
Its surviving count is dominated by a binomial variable with 2^d trials
and success probability 1−q. Hoeffding's inequality bounds the probability
of open fraction greater than 1−q/2 by exp(−q²2^d/2).
There are at most n3^(n−1) choices of direction and transverse face, since
each transverse bit can be fixed to zero, fixed to one, or left free.
For 2^d≥C_q n with q² C_q/2>log 3, all such fractions are at most
1−q/2 with probability tending to one. The total density concentrates
around (1−q)ρ(H_n)≥ρ(H_n)−q>1/2+δ/2. Thus one can retain a fixed positive
surplus and cap all these directional densities simultaneously.

For exact certificates there is an even smaller deterministic edit.
Fix 0<α<1/2 and r=⌊α(n−1)⌋. Delete every retained edge from rank r to rank r+1.
Every transverse face fixing at most r bits contains a site of transverse
weight exactly r. Indeed the fixed ones number at most r and the free bits
can raise that number to at least r because n−1−r≥r. Every such face now
contains a closed i-edge. The loss in total density is at most
binom(n−1,r)/2^(n−1), exponentially small in n for fixed α<1/2.
This rank deletion alone only rules out full cylinders.

## Majority switching makes every large transverse cylinder locally balanced

Take the signed cube with i-edge sign s_i(x)=(−1)^(Σ_(j<i) x_j). These signs
are independent of bit i. The product on every face is −1, since for i<j
flipping coordinate i reverses s_j whereas flipping j preserves s_i.
Multiplying every edge sign by vertex signs at its two endpoints preserves
every face product. Taking the positive edges therefore yields a C4-free
graph after any such switch. Every four-cycle in the cube is a coordinate
face, since its successive distinct-step directions must each appear twice.

Choose independent uniform signs Y_v at odd vertices. At each even vertex u set

    Z_u = sgn₊(Σ_(v~u) s_uv Y_v),  where sgn₊(0)=+1.

The final edge sign at uv is Z_u s_uv Y_v. At fixed u the n initial weighted
neighbor signs W_v=s_uv Y_v are independent uniform signs. Consequently
every edge has the same expected final sign c_n. For one of the neighbors
write T for the sum of the other n−1 signs. Averaging explicitly over W_v
gives [sgn₊(T+1)−sgn₊(T−1)]/2, which equals one for T in {−1,0} and zero
elsewhere. Exactly one of these two values has the parity of n−1. Hence

    c_n = 2^(1−n) binom(n−1,⌊(n−1)/2⌋),
    p_n = (1+c_n)/2 = 1/2 + 2^(−n) binom(n−1,⌊(n−1)/2⌋).                    (5)

In particular c_n is asymptotic to √(2/(πn)) by the central binomial
coefficient estimate. One can see the order without asymptotics. Summing
the final signs at u gives the absolute value of a sum W of n independent
uniform signs, so n c_n=E|W|. Hölder yields
(E W²)^(3/2)/(E W⁴)^(1/2)≤E|W|≤(E W²)^(1/2). Since E W²=n and
E W⁴=3n²−2n, this gives 1/√(3n)≤c_n≤1/√n.

Fix i and a transverse d-face F, with M=2^d potential edges. Their even
endpoints are M distinct vertices U_F. The open indicator for any one
depends only on the Y_v adjacent to its even endpoint. Changing Y_v
can therefore change the number of open sites in F by at most
a_v=|N(v)∩U_F|. We have max a_v≤n and Σ_v a_v=nM, whence Σ_v a_v²≤n²M.
The bounded differences inequality applied to the open fraction gives

    P(|p_i(F)−p_n|>t) ≤ 2 exp(−2t² M/n²).                                     (6)

Set t=1/n and d≥⌈5 log₂ n⌉. Then M≥n⁵ and the right side of (6) is at
most 2 exp(−2n). Union over all n3^(n−1) choices gives probability tending
to zero for any failure. For every sufficiently large n there is a single
C4-free graph such that

    |p_i(F)−p_n| ≤ 1/n for every i and every such F.                             (7)

For large n the full transverse cube satisfies the dimension cutoff. The
ambient edge density, the average of these n full-face directional fractions,
also lies within 1/n of p_n. In particular the construction has above-half
surplus of order 1/√n throughout all large cylinders, and its most open
such cylinder still has density tending to one half. Its surplus vanishes,
so it supplies no counterexample to the Erdős conjecture.

## Sharpness of the abstract pair-moment estimate

On the uniform space of k-sign vectors with exactly r positive coordinates,
where k≥2 and r≥k/2, all coordinate means are b=(2r−k)/k. The sign sum
is the constant kb. By exchangeability all off-diagonal correlations equal c.
Expanding the squared sign sum gives k²b²=k+k(k−1)c. Thus

    c = (kb²−1)/(k−1).

The subset Gram bound is equality on the full set of coordinates. For
thresholds t>c approaching c the strict cardinality bound approaches k
when b²>c. This example is an abstract sign distribution. A prescribed
realization as the signs of a C4-free cube was not used.
