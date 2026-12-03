# Independent review of the uniform sparse cone

Root review, 3 December 2026. This is a paper review of
`../audit/SPARSE_CONE.md`, not a Lean receipt or root solution. The separate
single-step ray theorem has a successful exact Lean receipt.

The claimed cone is `10h <= s`, where `B/Q = 2^s`, with starts at least `B`
and less than `2A` by the explicit margin `38359 B / 1000000`. It is uniform
in the representation height and common dyadic scaling.

I checked the following mathematical points against the derivation and the
independent replay from the bounded-basis worker.

1. Minimal signed binary weight obeys the stated even and odd recurrences.
   The unit Lipschitz bound implies `w(4n+1)=1+w(n)`, proving that the
   alternating-bit shift has signed weight `2m+1`. A difference of two
   residuals each with at most `m` binary coins therefore cannot equal it,
   including when the original residual payment contained repetitions.
2. At totals in `[B,2A)`, either the optimum has one nonbinary center or it
   is purely binary and has a copy of `B`. Selecting that copy as center
   handles the latter case. The capacity formula counts arbitrary copies
   of `B` and canonical lower binary digits; it does not inadvertently
   assume every binary denomination is used at most once.
3. At a fixed ray phase, each ordered residual pair fixes a nonzero signed
   denomination difference. The multiplicity-two bound applies in either
   orientation. A denomination and residual fix a unique starting site,
   so the bound `W-d <= 2 M^2` counts sites without an extra multiplicity.
4. The fractional transfer retains an optimal high submultiset of mass
   at least `B`. All appended powers lie below `B` in this cone. Its
   dimension inequality `s'-h' >= s-h+1` and `h' <= h` preserve `10h'<=s'`
   even when the raw dimension decreases. Its start remains at least `B`.
5. Strict increase of `s-h`, or equivalently strict decrease of
   `log2(2^h Q)` in one fixed system, prevents a repeated state. Summing
   over every admissible `(s,h)` safely overcounts arbitrary trajectories,
   including downward jumps in dimension and their entire last windows.
6. The integer entropy estimate gives the squared-ball factor
   `2^(-3s/50)`. The shift and extension fit the same upper bound. The
   cubic estimate and grouping into forty-term blocks give the stated
   tail `320 * 2^-25`. Together with the exact rational initial sum it is
   strictly below `38359/1000000`, so the interval condition is preserved.

No concrete gap was found. The result excludes only the sparse cone; the
initial ray supplied by an arbitrary first nonbinary coin can lie outside
it. Cone amplification or another global argument is still required.
