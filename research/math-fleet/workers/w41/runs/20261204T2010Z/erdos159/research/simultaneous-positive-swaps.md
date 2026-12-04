# Simultaneous private swaps and mixed supports with one zero root

**Scope.** This hand argument applies to supports of any size with exactly
one zero-private root. It gives a local boundary bound under a simultaneous
exchange. It does not bound the sum over all exchanges or prove Erdős 159.

Let I be a maximum independent set of a finite C4-free graph G, maximizing
the number of roots with nonempty private fibers among all maximum sets.
Write J for its positive roots and Z for its remaining roots. Choose one
private neighbor p(v) at every v in J. Let H be the actual graph on J with
uv an edge precisely when p(u),p(v) are adjacent. For every vertex outside
I let S(q) be its old neighborhood in I.

## Exact simultaneous exchange

For any independent T in H, set R=p(T) and I_T=(I minus T) union R. The
representatives are distinct, are outside I, and avoid every surviving old
root. Independence of T in H makes R independent, so I_T is independent
and has the same cardinality as I. Each new root p(v) has v as a private
neighbor: old roots are mutually nonadjacent, and the private representatives
from other roots do not meet v. Thus every one of the |T| new roots is positive.

Let Q_T be the old outside vertices q satisfying all three conditions:

1. S(q) meets Z in exactly one root z(q);
2. the positive part of S(q) is nonempty and contained in T;
3. q avoids every vertex of R, including representatives whose old roots
   need not belong to S(q).

Then for each z in Z, its entire new private fiber is exactly

`P_z(I_T) = {q in Q_T : z(q)=z}`.                         (P1)

Indeed a new private vertex at z cannot be an old root: old I is independent.
It meets z, avoids all surviving roots other than z, and avoids R. Its old
support must contain a positive root from T, since a singleton old support
{z} would contradict z being zero-private. Conversely these three conditions
make z the sole neighbor in I_T. The candidate q cannot itself be in R since
every member of R has old support exactly one positive root.

Let L_T be the positive old roots outside T that lose all private neighbors
in I_T. Since the other surviving old positives stay positive and all |T|
new roots are positive, the exact change in positive-root count is

`rho(I_T)-rho(I) = |z(Q_T)| - |L_T|`.                    (P2)

Every v in L_T has its old representative p(v) touched by some member of R:
it is still outside I_T, remains adjacent to v, and no surviving old root
apart from v was ever its neighbor. Consequently L_T lies in the external
neighborhood of T in H. Primary optimality and the C4-free size-two bound
on a private fiber of a maximum set give

`|z(Q_T)| <= |L_T| <= |N_H(T) minus T|`,
`|Q_T| <= 2 |L_T| <= 2 |N_H(T) minus T|`.               (P3)

In the triangle-free case the factor two becomes one: two private vertices
at the same root must be adjacent by maximum cardinality, giving a triangle
with that root. The bound with the distinct zero roots requires neither
triangle-freeness nor the private-fiber size bound.

## An arbitrary-support consequence for isolated positive roots

Suppose q has exactly one zero support root and a nonempty positive support
U consisting entirely of isolated vertices of H. If q avoids every p(v)
for v in U, take T=U. This has empty external neighborhood and q belongs
to Q_T, contradicting (P3). Hence q meets the representative of a root in
its own support. Such a near charge forces that root's private fiber to be a
singleton, and two distinct q cannot charge the same root (they would both
be common neighbors of the root and its representative). Thus all these q,
including those with arbitrarily large positive support, jointly inject
into the singleton roots that are isolated in H. Primary optimality and
isolation are necessary hypotheses in this argument.

In a triangle-free graph the near charge itself is impossible: q, its
support root, and the private representative would be a triangle. Hence
there is then no one-zero mixed vertex all of whose positive roots are
isolated. More generally, let h be the number of nonisolated roots of H.
Every one-zero mixed vertex avoiding all representatives in its own
positive trace has a nonisolated root in that trace. Choose one such root
and pair it with the unique zero root. This assignment is injective by
C4-freeness. The far one-zero family, across all support sizes, therefore
has size at most h*|Z|. This improves the naive J-by-Z budget if many
positive roots are isolated but gives no improvement when H has no isolates.

## What the result does not do

A general positive trace can contain an edge of H; then its two oriented
endpoints do not give an independent T for this construction. Even when a
trace is independent, its external neighborhood need not be small, and
different T can use the same loss orientations. Condition 3 also concerns
the whole selected T, not merely its intersection with the old support of q.
No global cardinal bound is obtained by summing (P3) over overlapping
exchanges. Vertices with at least two zero support roots are not converted
to private vertices by exchanging only positive roots. These are real
remaining obstacles to a fixed exponent improvement.

## Exact finite check and independent review

`simultaneous_positive_check.py` checks (P1)--(P3), the triangle-free
coefficient, positivity of every inserted representative, and the joint
isolated-support singleton charges. It enumerates every primary-optimal
maximum set, representative selection, and nonempty independent swap set in
all 8,597 labeled C4-free graphs of orders 1 through 6 and in 400 seeded
samples of orders 8 through 16 (seed 15941204). The original raw output
and process receipt are saved beside this note. The command exited zero
with empty stderr and matching pre/post source hashes.

The exhaustive portion checked 41,224 independent swaps, including 9,432
with at least two roots. The sample checked another 6,033 swaps, including
2,991 multi-root swaps. It contained 66 eligible occurrences with at least
two positive roots. An actual 14-vertex example in the raw output has
old support {5,7,9}, swaps T={5,9}, gains old zero root 7 and loses old
positive root 12. Thus the multi-root part of (P1) was exercised on a
support that no single positive swap would turn private. The same vertex
or graph can occur in different choices; these counts are not counts of
distinct isomorphism types.

An independent reviewer checked the exchange, both directions of (P1),
the exact score balance and the external-neighborhood inclusion. In
particular a multi-swap can destroy both members of an old double fiber
using two different representatives, so the one-swap singleton-loss
criterion has not been applied to L_T. The isolated-root argument must
choose T equal to the vertex's own trace, as done above. These hand proofs
and finite checks are distinct from a Lean result or an official solution.
