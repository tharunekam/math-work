# Consecutive-modulus refinement of the odd-side reuse bound

Status: ordinary proof independently reviewed by the root agent; not Lean checked.
This is a necessary constraint on an integer Sidon ruler, not a bound proving
Erdos30.erdos_30. The original moduli_verifier.py receipt does not include
this refinement.

Use the definitions and hypotheses of varying-modulus-and-side-reuse.md:
A is an integer Sidon ruler in [0,D], |A|=k>=2; U_w consists of represented
odd positive differences at most 2w-1; E(t) counts represented even positive
differences at most t; G_M(w) counts carries whose doubled classes all lie
in the last w antipodal classes modulo odd M>D.

Let J consist of ell>=1 consecutive odd integers, all greater than D, with
2w-1 <= (M-1)/2 for every M in J. Define

    K(ell) = floor((1+sqrt(1+8(ell-1)))/2).

Then

    sum_{M in J} G_M(w)
      <= sum_{u in U_w}
           min(ell, min(k-2,K(ell)) + E(2w-1-u)).       (1)

Together with the earlier lower bound, this also bounds

    sum_{M in J} max(0,h_M(w)-floor(r_M/2)).

## Proof

Fix the unique odd side pair P of length u in a good carry and write sigma
for its pair sum. Every partner Q has pair sum sigma+M or sigma-M.

If sigma<D, the minus sign is impossible since M>D. If sigma>D, the plus
sign is impossible since all pair sums are at most 2D. If sigma=D, neither
sign is possible. Thus every possible partner for this fixed P has one
globally fixed sign throughout J.

For a double partner Q={a,a}, the equation is 2a=sigma+M or
2a=sigma-M. As M runs through ell consecutive odd integers, all possible
a lie in an integer interval of span ell-1. Any v old marks in that interval
have v(v-1)/2 distinct positive differences, each at most ell-1. Consequently
v<=K(ell). Such a double partner cannot use either endpoint of P, so there
are at most min(k-2,K(ell)) possible double partners.

A nondouble partner has an even positive difference at most 2w-1-u.
The integer Sidon property allows at most one pair for each such
difference, giving at most E(2w-1-u) nondouble partners.

There is also a total bound of ell partners: each M determines the one
possible partner pair sum, and Sidonicity gives at most one unordered pair
with that sum. Thus the total for P is bounded by the minimum in (1).

Finally, equal selected odd differences identify the same P. At any
fixed M the selected P determines at most one carry; a fixed P and Q
determine exactly one modulus. Summing the bounds over represented odd
u proves (1).

## Remaining limitation

This is an upper bound on possible use of short odd side pairs. No lower
demand for these good carries in terms of the excess k-sqrt(D) or a
perfect-difference-set gap has been established. In particular, when the
tail contains at most half the doubled classes, its known lower-demand
term vanishes. This refinement does not close the root upper bound.
