# Coupled incidence constraints around an independent set

Status: mathematical derivation, not a Lean-verified theorem and not a solution
of Erdős 159. The full power-saving claim remains unproved.

Let G be a finite simple C4-free graph, let I be an independent set, let
H = V(G) \\ I, and put a = |I|, m = |H|. For x in H define the support
S(x) = N_G(x) ∩ I and k(x) = |S(x)|. Let d_H(x) count neighbors of x in H.

## Pair packing

Distinct x,y in H have |S(x) ∩ S(y)| at most one: two distinct common
anchors together with x,y would give a C4. Thus each unordered pair of
anchors belongs to at most one support, and

    sum_{x in H} binom(k(x),2) <= binom(a,2).

For maximum I, every outside vertex has nonempty support. Its private fibers
(vertices with support exactly {v}) have size at most two, by the single-anchor
exchange and C4 exclusion. These yield the elementary quadratic baseline in
the companion Lean file; maximality alone does not justify the private bound.

## Coupling with edges inside H

For a fixed v in H, the supports S(w) with w in N_H(v) are pairwise disjoint.
Indeed, if distinct w,z both meet an anchor i, then v,w,i,z are four distinct
vertices and the edges v-w-i-z-v form a C4. The vertices are distinct because
v,w,z lie outside I, and the graph has no loops.

Therefore

    sum_{w in N_H(v)} k(w) <= a,

and summing over v, reversing the finite incidence sum, gives

    sum_{w in H} k(w) d_H(w) <= a m.

This is a restriction on the graph induced by the outside vertices in addition
to the linearity of their support family. It does not require I to be maximum.
In particular, if r > 0 and k(w) >= r for every outside vertex, then d_H(v) <= a/r for
every v. This degree bound is only useful when the support lower bound r is
large relative to a/sqrt(|V(G)|).

## Why this does not yet give the required power

The near-square-root regime is compatible with these inequalities: if
n = |V(G)|, a is about sqrt(n) times a slowly growing factor L, typical
support size is about L and outside degree about sqrt(n). Then the coupled
sum has the same scale as a m. Pair packing also has the same scale on both
sides. Consequently a proof cannot infer a fixed exponent saving from these
two inequalities merely by substituting typical degrees or applying
Cauchy-Schwarz; an additional structural estimate is required.

The global-exchange and skeptic notes explore two such estimates. Their
restricted conclusions must retain their hypotheses. High-degree bipartite
incidence examples can have very large support sizes while already having a
linear-size independent set, so such examples disprove proposed intermediate
lemmas without disproving the main Ramsey conjecture.

## Literature boundary

Verstraete's survey, *Recent Progress in Ramsey Theory*, arXiv:2503.22094v2,
Section 1.2, Conjecture 3, explicitly separates the conjectured fixed power
saving for R(C4,t) from the known logarithmic improvement:
https://arxiv.org/html/2503.22094v2

Forey, Fresán, Kowalski, and Wigderson, *Spectrally indistinguishable
pseudorandom graphs*, arXiv:2511.21351v1, Section 2.3 and Theorem 5.3, discuss
the independence-number difficulty and construct additional dense C4-free
examples. Their spectral results are not a universal lower bound on the
independence number:
https://arxiv.org/html/2511.21351v1

These sources are context, not imported mathematical assumptions in a Lean proof.
