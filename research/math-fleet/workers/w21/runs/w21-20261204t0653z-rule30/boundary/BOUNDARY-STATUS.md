# Periodic-boundary obstruction track

This is research towards `Rule30.centerColumn_not_eventually_periodic`, not
completion of that theorem. No new proof of Q01 or of any period exclusion is
claimed here. `LocalEnergyObstruction.lean` is a proposed small verification
target; its checker status is pending until the root records a receipt.

## Exact finite-left model and open interface

Let bit j of a nonnegative integer X be the cell at spatial position -(j+1).
With a white boundary at position 0, the update is

    F(X) = (X >> 1) xor (X or (X << 1)).

At a black boundary time t, the actual Rule 30 rule forces the cell at -1 to
be `not w(t+1)`. The existing effective-boundary identity replaces the driver
by `w(t) and w(t+1)`. In particular, an alternating center would produce a
finite nonzero start for this white-driven left half with F^(2k)(X) odd for
every k. Excluding such a start is the sponsor's existing open proposition
`Rule30PeriodTwo.Q01`; the reduction is not new work.

Sources, immutable sponsor pin:
`WolframInstitute/Rule30PrizeKit@9cf48d591785a51168f591c763de379ae7bb22b6`.
`sources/Rule30PeriodTwo.lean` has Git blob
`8d98dbc51f5ecf906b1d25d7db726e9038617230` and
`sources/Rule30AlternatingTraceBridge.lean` has blob
`0b62ff84bf0c817d58b10551de49b5c3324323b2`.
The latter records an already-proved equivalence of Q01 with mortality of
the growing guarded frontier. Neither open proposition is discharged here.

## Exact obstruction to the proposed additive energy

For a block length r and nonnegative functions W0,W1 on r-bit words, define

    E(X) = sum for j=0,...,bitLength(X)-1 of
             W_(j mod 2)(bits j,...,j+r-1 of X).

Bits above the most significant bit are zero. The sum has **no windows
starting at negative indices**. If it is instead written as an infinite
sum over j>=0, impose W0(0^r)=W1(0^r)=0. Translation-invariant weights are the
special case W0=W1. A list definition of exactly this finite sum appears in
`LocalEnergyObstruction.lean`, with low bit first.

The exact transition

    F(3)=6, F(6)=13, 13=4*3+1

has odd endpoints. The low-first bit lists are [1,1] and [1,0,1,1]. Every
window of the initial list occurs again two positions farther left in the
output, with the same spatial parity. The only added terms are the windows
starting at output indices 0 and 1. Both have nonnegative weights. Hence
E(13)>=E(3), for **every** r and every pair of weights in this class.

Consequently no energy of this precise form can strictly decrease on
**every odd-to-odd two-step transition**. This rules out a proposed uniform
descent proof, not the mathematical conjecture. The seed 3 does not survive
forever: F^2(3)=13, F^4(3)=55, F^6(3)=222. A descent argument imposed only
on states satisfying longer survival constraints can omit this transition.
Low-end padded windows, signed weights with a separate boundedness proof,
phase-history state, and nonlocal energies are also outside this result.

## Computational provenance

`potential_search.py` originally checked block lengths 1,...,6 and spatial
moduli 1,2 against all odd inputs less than 2^11 with odd two-step output.
Each linear program returned a rational dual obstruction, verified using
exact Python Fraction arithmetic (`potential-search.json`). These finite
experiments suggested the much simpler all-block-length identity above.
The analytical one-transition argument supersedes the LP search for this
class; no further range enlargement is needed.

## Remaining mathematical gap

A contradiction must use more than unconditional nonnegative local energy
descent. The current task remains to prove that every finite left seed
eventually violates the prescribed black-time constraints for an arbitrary
periodic boundary, or to find a weaker invariant specific to the actual
single-seed orbit. The period-2 Q01 case already contains a substantial open
gap. The existing negative-column aperiodicity, effective-driver identity,
finite-prefix bijection, auxiliary-frontier reconstruction, and word-family
exclusions are credited to the sponsor library, not claimed as new results.
