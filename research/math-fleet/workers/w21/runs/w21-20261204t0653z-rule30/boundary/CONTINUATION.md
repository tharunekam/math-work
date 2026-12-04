# Boundary continuation: exact mechanism classification and falsified energies

**The full Rule 30 theorem remains open in this work.** This checkpoint
contains a proposed universal classification of one finite prefix-extension
mechanism and exact counterexamples to two numerical energy candidates.
`PrefixExtensionClassification.lean` contains a proof attempt awaiting the
canonical Lean checker; a source file is not a checker receipt.

## Complete classification of the two-bit extension mechanism

With the low bit nearest the white boundary, let

    F(X) = (X >> 1) xor (X or (X << 1)),
    H(X) = F(F(X)) >> 2.

The new helper expresses H using only right shifts, XOR and OR. Therefore H
commutes with deleting a low bit: H(X>>1)=H(X)>>1. In particular, a finite
fixed point of H has a fixed-point tail X/2. Strong induction on X then
reduces the classification to two possible low-bit extensions of each
already-classified tail. The proposed Lean proof uses exactly that argument
and 28 decidable finite implications, rather than extrapolating a bounded
search.

The resulting fixed set is

    {0,1,3,6,12,13,25,27,50,55,100,111,200,222}.

For an independent derivation, write s for a four-bit sliding window. The
local condition H(X)=X determines its next higher bit uniquely. On states
s=0,...,15, the successor states are

    [0,0,9,1,2,10,3,11,4,12,5,13,6,6,15,7].

Only states 5 and 10 enter a nonzero cycle; they cannot occur as the low
window of an eventually-zero finite fixed point. Following each of the
other states to 0 reconstructs the same 14 integers. The root independently
checked all 32 Boolean local inputs, the transition table, and all listed
fixed points. The table and finite extension computations are retained in
`prefix-extension-certificate.json`.

Requiring both X and F²(X) to be odd leaves exactly 3,13,27. Their return
orbits start

    3 -> 13 -> 55 -> 222,
    13 -> 55 -> 222,
    27 -> 111 -> 444.

Consequently every odd seed in this prefix-extension class has a white
boundary-neighbor cell by step 2, 4 or 6. This limits the extension mechanism
used in the preceding energy obstruction. It **does not classify all finite
seeds that survive many black-time constraints** and does not prove Q01.

## Why the future-conditioned numerical energy candidates fail

The next experiment restricted the descent domain to finite seeds surviving
six successful two-step returns, so it excludes the short-lived example
X=3. The energy still used nonnegative weights on length-8 windows starting
at nonnegative indices, with weights depending on spatial parity and with
zero weight for the all-zero window.

A linear program fitted an energy decreasing strictly on all 1024 such
seeds below 2^17. The recovered rational weights were checked exactly on
that entire finite training set. Appending arbitrary higher bits preserves
the first six return parities because those parities depend on only the
first 13 input bits. Longer tails immediately falsified this candidate:

    X = 2175279969022226846622219727998066002019229,
    F²(X) = 8824543601538625580669094041815314414976459,
    E(F²(X)) - E(X) = 233.

X and its first six return images are odd. There were 817 exact
counterexamples among the 3000 reproducibly generated longer-tail trials.
After adding 200 of these states, a second rational candidate fit the
enlarged finite set strictly but failed on 747 further trials. Sparse exact
weights, the exact counterexample orbits and energy changes are recorded
in `conditioned-potential-search.json`; the script fixes its random seed.

The final floating-point linear program reported infeasibility, but its
rational dual reconstruction **did not verify**. Therefore this checkpoint
claims only the exact falsification of the two stored candidates, not a
proved no-go theorem for the six-return-conditioned energy class. The
unconditioned all-block-length obstruction in `LocalEnergyObstruction.lean`
is a separate analytical argument with a separate proposed checker target.

## What the next argument must establish

The current missing implication remains the same substantive one: an
actual finite seed cannot satisfy the black-time constraints forever under
an arbitrary periodic boundary. Even the alternating-boundary Q01
interface is unresolved. Neither a complete classification of H-fixed
seeds nor an energy fitted on bounded-width survivors supplies that
implication. A further candidate must control arbitrary higher tails or
exploit a proved property specific to the actual one-black-cell orbit.

This checkpoint provides no weakened replacement for
`Rule30.centerColumn_not_eventually_periodic`, no new custom axiom, and no
claim of an upstream-ready solution.
