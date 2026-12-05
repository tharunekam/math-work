# Generation 4: even-distance paired observability

The earlier generation-3 odd-distance bound and even-distance ray formula
(`Rule30WestClockPivots`, source 690c0a0277ddcd0b609fb244fb27b4fbe1146630)
leave even spacings open. This extension is an all-width conditional obstruction,
not an enumeration of additional widths.

Write D_j(t) for the actual singleton moving-west diagonals; the recurrence is
D_{j+2}(t+1)=D_j(t) XOR (D_{j+1}(t) OR D_{j+2}(t)).
Suppose two forever-white diagonals enclose a strip of even width d=2m+2,
after a sufficiently late onset. Suppose the first interior diagonal has
least period 2Q and complements under time shift Q. Take the 2Q phase
histories and pair each with its Q-shift. At each phase, retain the m+1
odd coordinates in the first strip and the m odd coordinates beyond
site one in the second; the omitted bit is its complement. Two histories
with the same code agree on both entire initial strips: shift the earlier
odd-boundary coordinate-recovery theorem by one position and use the
fixed left wall. If two equal paired states choose distinct next inputs,
both paired inputs differ (complementarity), so the even-boundary parity
formula forces BOTH adjacent-ray white parities to be zero. Therefore,
if at least one of those two parities is odd at every phase, future
first-input traces are determined by the code. There are only
2^(m+1)*2^m codes. As the least period is 2Q, its distinct phase traces
inject into these codes.

Contraposition: whenever 2Q > 2^(d-1), at some actual late phase both
paired ray parities vanish. The Lean statement specializes directly to
the canonical singleton with anchors A=i-N and A-Q, and uses the actual
time-shifted histories, not arbitrary synthetic words. The first ray at
a phase T has cells at physical positions i-T+s+1 at ages T+1+s
(s=0,...,m), so this is an actual nonlinear gate parity along an
east-going characteristic. There is no assertion that both parities
cannot vanish. This bound is weaker than the odd-distance bound, and
does not eliminate every even spacing or reach the center. It isolates
a simultaneous erasure requirement for any short even spacing around
a doubled clock, rather than assuming determinism of the masked east.

Next: use the singleton-specific gate values on these two rays to
exclude or control simultaneous erasure, then improve the calibrated
western clock region or obtain a constraint reaching the sparse Lucas
carry pivot. For the root the missing cofinal mismatch quantifier remains
unchanged. No root filing.

Source: integrated checker module Rule30EvenClockPair.lean. The checker
receipt for this source is pending at this commit; previous complete
verified archive is 6a06cc08cc5413fdac02dab2a3f0f8d87551e655.
