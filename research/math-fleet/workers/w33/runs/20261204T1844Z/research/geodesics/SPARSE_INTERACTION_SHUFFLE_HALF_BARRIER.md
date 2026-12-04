# A half-rate barrier for sparse intrinsic sign dependencies

## Scope and finite theorem

This is an ordinary counting argument extending the window method beyond
disjoint blocks. It is a scoped maximum-antipodal-geodesic result, not a
new density estimate, not a reduction of arbitrary invariant laws to local
rules, and not a solution of Erdős 86. No literature novelty is asserted.

For N coordinates, prescribe sets D_i subset [N] minus {i} and arbitrary
functions a_i from subsets of D_i to {+1,-1}. A permutation is successful
when at each step the intrinsic sign a_i(the earlier coordinates in D_i)
matches the alternating target +1,-1,+1,-1,... . Let A_N be the fraction
of successful permutations and d_i=|D_i|. For any positive integer q,

    A_N <= 2^(-N) (1+N/q)^q
                        product_i (1+d_i/sqrt(q)).        (1)

In particular, if the average dependency degree

    dbar_N=(sum_i d_i)/N

satisfies dbar_N=o(sqrt(N)), then

    limsup_(N->infinity) A_N^(1/N)<=1/2.                  (2)

The functions and dependency sets can vary arbitrarily with N, the
dependencies need not be symmetric, and no bound on in-degrees is needed.
Square-freeness is not used in the proof.

## Independent random windows

Give every coordinate an independent uniform color in {1,...,q}, then
order coordinates by color, choosing an independent uniform order within
each color class. The resulting coordinate permutation is uniform.
For instance, for any particular permutation its probability is

    q^(-N) sum_{ell_1+...+ell_q=N} 1/(ell_1!...ell_q!)
      =1/N!,

by the multinomial theorem. Empty windows are allowed.

Conditional on all colors, mark coordinate i as ambiguous if some
j in D_i has the same color. Write R for the number marked and ell_j for
the window sizes. Every unmarked coordinate has a fixed intrinsic sign:
its earlier dependencies are exactly those with smaller colors. As in
`BOUNDED_BLOCK_SHUFFLE_HALF_BARRIER.md`, a union bound over all assignments
of signs to the marked coordinates gives

    P(success | colors)
       <=2^R / product_j binom(ell_j,floor(ell_j/2)).       (3)

Using the central binomial bound and arithmetic-geometric mean,

    product_j binom(ell_j,floor(ell_j/2))
       >= 2^N / product_j (ell_j+1)
       >= 2^N / (1+N/q)^q.                                (4)

Thus it remains to bound E[2^R]. No artificial independence of rank
parities is assumed; the colors are genuinely independent, and sorting
them followed by random tie breaking gives the exact uniform permutation.

## Witness graph estimate

Let B_i be the event that coordinate i is ambiguous. Expanding a product,

    E[2^R]=E[product_i(1+1_B_i)]
           =sum_{U subset [N]} P(all B_i, i in U).         (5)

For each i in U, choose one witness f(i) in D_i whose color agrees with
that of i. A union bound over these choices gives

    P(all B_i, i in U)
       <=sum_{f in product_{i in U}D_i}
                P(color(i)=color(f(i)) for all i in U).  (6)

For a fixed choice f, form the simple undirected graph with edges
{i,f(i)}. Every vertex of U lies in a nontrivial component; self-loops
are excluded by i notin D_i. For a component with v vertices, its color
equalities have probability q^(-(v-1)). Different components involve
disjoint independent color variables. If u of its vertices belong to U,
then v>=2 and u<=v, so v-1>=u/2. Summing over components gives

    rank(witness graph)>=|U|/2,
    P(all witness equalities)<=q^(-|U|/2).                (7)

This is valid even when different directed witnesses define the same
undirected edge. There are product_{i in U}d_i possible choices; if some
d_i=0 the set of choices is empty and the term vanishes. Substitute (7)
in (6), then sum (5), to obtain

    E[2^R]<=sum_U product_{i in U}(d_i/sqrt(q))
           =product_i(1+d_i/sqrt(q)).                     (8)

Combining (3), (4), and (8) proves (1).

## Asymptotic choice and exceptional coordinates

Use log(1+x)<=x in (1). The overhead logarithm divided by N is at most

    (q/N)log(1+N/q)+dbar_N/sqrt(q).                        (9)

When dbar_N=o(sqrt(N)), take an integer approximation to
q=sqrt(N)*max(1,dbar_N). Then q/N tends to zero and the second term in
(9) also tends to zero. The elementary limit x*log(1+1/x)->0 as x->0
handles the first term, proving (2).

One can also declare a set Z of coordinates ambiguous from the start.
Its total cost is at most 2^|Z|. Expanding (5) only over the others gives
the alternative bound

    A_N <= 2^(-N)(1+N/q)^q 2^|Z|
                         product_{i notin Z}(1+d_i/sqrt(q)). (10)

Consequently o(N) exceptional coordinates can have completely unrestricted
dependencies, provided the remaining coordinates have total dependency
degree o(N^(3/2)). No claim is made that a general cube graph admits such
an exceptional-set description.

## Cube interpretation and its easier density bound

On the unoriented edge in direction i at a vertex x, define its retained
sign by

    sigma_i(x)=(-1)^(sum_{j!=i}x_j) * a_i(x restricted to D_i).

This is independent of x_i, as an undirected edge rule must be. For a
geodesic starting at zero, before adding i the set of present coordinates
has size equal to the path depth. Therefore retained edges are exactly
the alternating-intrinsic-sign successes counted above.

For any other antipodal root x0, replace x by x0 symmetric-difference S,
where S is the set of already-flipped coordinates. The fixed parity
factor from x0 and the fixed local configuration x0 restricted to D_i
are absorbed into a new arbitrary function on the same D_i. Hence the
finite estimate is uniform over all antipodal roots.

If D_i omits even one coordinate other than i, toggling that coordinate
reverses sigma_i. Direction i then has exactly half its edges retained.
Only directions with D_i=[N] minus {i} can have a different density, and
there are at most (sum_i d_i)/(N-1) such directions for N>1. Under the
hypothesis of (2) their proportion tends to zero. Thus the asymptotic
half-density statement for these models is elementary; the work in this
note is the stronger maximum-geodesic estimate.

For the linear-parity family
sigma_i(x)=(-1)^(c_i+sum_j b_ij x_j), the intrinsic dependency set is
D_i={j!=i:b_ij=0}. Therefore (2) excludes an above-half max-pair rate
when the average number of zero coefficients per row is o(sqrt(N)).
Whether the graph is square-free must be checked separately; the usual
condition that each pair b_ij,b_ji contains at least one 1 suffices, but
is not needed by this counting proof.

`check_sparse_shuffle.py` checks the witness-rank statement exhaustively
for small directed witness maps, exact ambiguity moments for small
dependency families, and the conditional window count for sample intrinsic
rules. These finite checks do not replace the unrestricted proof. The
general theorem has not been formalized in Lean.
