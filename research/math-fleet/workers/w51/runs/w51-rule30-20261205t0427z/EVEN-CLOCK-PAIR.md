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

## Transport to actual dyadic Lucas coefficients

The even-strip observation is exactly a characteristic on the physical
singleton orbit. Set R_d(t) = x_t(t-d), with absolute right depth d.
For a moving-west strip whose coordinate zero is diagonal i, the ray
whiteParity at age T and length r is XOR_{s<r} (1+R_{2T-i-2}(T+s)).
Thus for r=2^h, h>0, the parity is Delta^{r-1} R_{2T-i-2}(T)
over F_2: all binomial coefficients of order r-1 are odd, and r is
even. No spatially shifted surrogate seed is used.

Every finite actual western collar eventually has a common power-of-two
period P (the established diagonal stabilization recurrence). If a
paired erasure occurs at some late T=c, its two erasures persist at
c+P*k and c+Q+P*k for all k>=0. For H=2^K divisible by P this includes
c+H and c+Q+H for every sufficiently large K. The two physical depth
indices are d=2H+2c-i-2 and d'=d+2Q.

Using the sponsor's [Rule30SameAgeLucasCarry](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4ccbd62691332643e485fcc55dbe79f15dde3252/lean/Ruliology/CellularAutomata/Rule30SameAgeLucasCarry.lean),
band(K,d,v)=Delta^v R_d(H) when v<H and 2v<d. The forward shift
operator E satisfies E=I+Delta in F_2. Hence, for the constant c,
Delta^{r-1} R_d(H+c) =
XOR_{u submask c} band(K,d,r-1+u). This is zero at the paired erasure.
The second zero is the analogous sum with c+Q and d'. For all
sufficiently large K the vacuum and fit inequalities hold for both sums,
since the offsets are at most c+Q+r-1, independent of H, whereas d
grows like 2H. Consequently a too-short even strip around the doubled
clock forces two explicit finite-submask high-band cancellations at
every sufficiently large dyadic age, at fixed offsets from the
western edge. This is a necessary condition, not a proof of nonzero
carry at d=H+r (the physical center). The unresolved step is to
control these actual nonlinear bands, not to assume either erasure
or persistence in an arbitrary driven east.

The transport module Rule30EvenClockLucas.lean formalizes forward
differences, the dyadic window identity, exact right-ray depth, and
arithmetic persistence of double erasure. The last shift-operator
expansion into the sponsor's band notation is the mathematical
derivation above; it is not a dependency of the Lean declarations.

## Verification correction

First build 47479484094 (source 7b37a650f2f7af76200c8c850f88aea6190b6d98)
rejected the new module for reserved identifier rec, missing reductions
of Boolean case splits and zero-add coercions. No new declaration
was accepted in that build. The old helpers still passed. The present
source fixes those exact elaboration failures and adds the physical
Lucas transport. Await the new actual checker receipt before treating
any new declaration as accepted.
