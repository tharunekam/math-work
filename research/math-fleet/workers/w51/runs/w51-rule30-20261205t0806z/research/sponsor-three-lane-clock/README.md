# A uniform three-lane clock for the seven-spaced moving strip

Galindo's suffix recurrence in the pinned Rule30PrizeKit proves that the first `w` internal lanes have period `28 * 2^w`. The new bound is `28 * 4^(w/3) * 2^(w%3)`, with integer division. It holds for every suffix from the initial tick. At width 63 it saves a factor of 2,097,152. Both original local tests, `localPin` and `localG`, repeat after the corresponding shorter spike-count shift.

For any prescribed even-period pair of input signals, the next three lanes have period dividing four times the input period. To see this, label a triangular permutation of the eight states by its seven conditional flips. One physical step reverses the parity of the last four flips. Every even-sign element has fourth power equal to the identity. The time word for a full input period therefore gives the same fourth-power identity at every starting time. The input 0,2 repeated, starting from three white cells, has least output period eight. Thus four is sharp for arbitrary even-period input pairs.

`W51ThreeLaneAction.lean` tracks the exact action of the arbitrary drive and proves the sharp example. `W51StripClock.lean` applies it to every row of the original sponsor model and to both tests. The ordinary-kernel verdict is pending. The independent executable audit covered 4,096 composition identities and 3,057,824 physical steps.

Sponsor source: WolframInstitute/Rule30PrizeKit, commit `46066f978db53af2857705061b9e08fad91203bb`, modules `Rule30MassCounterexamples` and `Rule30Certificates.SevenSpikeCutoffs`. The singleton-center conjecture remains open.
