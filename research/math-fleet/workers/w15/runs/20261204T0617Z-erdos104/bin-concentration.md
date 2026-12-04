# Actual deficit bins for perpendicular pin-circle families

## Scope and current verification status

This note records the concrete geometric theorem implemented in
`ColoredPins.lean` and the independent one-pin count in `SinglePin.lean`.
They extend the already checked `SeparatedPins.lean` by copying its frozen
body and adding new declarations. Hosted run `47289524117` at commit
`7d256e6b3bb2fbf8e6567eeef89dd31d4621ae99` completed successfully for all
thirteen source files and all 59 distinct public theorem audits, including
`ColoredPins.lean`, `SinglePin.lean`, and `PinCircleInjective.lean`.
The source snapshots below match that exact committed version. The check
rejects compiler errors, warnings, proof placeholders and axioms outside
`propext`, `Classical.choice`, and `Quot.sound`.

The first bin-file attempt had one elaboration failure in the generic rank
construction: an underspecified filter was inferred as an equality singleton
filter. The corrected version explicitly supplies the bin fiber and element.
The failed attempt is preserved; only the corrected source hash below has a
successful complete receipt. The current frozen source hashes are:

| Source | SHA-256 |
| --- | --- |
| `ColoredPins.lean` | `1ce68aa5418f690916f03d7823c32b6efcc175ccf3712f88b765af0607b69676` |
| `SinglePin.lean` | `df5133d512a55d3d70d60966f9f4dd1204e6bc2068224d68cacbf0096e497a6e` |
| `PinCircleInjective.lean` | `3af7f11898b934f25fac70bf88066992df80324057f4059944ded81df3f4bc1c` |

These are restricted geometric results. The full original Erdős 104
conjecture remains open, and no reduction from an arbitrary planar point
configuration to the hypotheses below is asserted.

## Exact finite objects

Let `B` be a finite set of real coordinates, representing the blue points
`(x,0)`. Let `F` be a finite set of pairs `(h,C)`, where `C` is an actual
Euclidean circle and `h` is a pin height. Each member is assumed to satisfy:

1. `1 ≤ h < 2`.
2. `C` has radius one.
3. `(0,h)` belongs to `C`.
4. Two distinct coordinates `x,y ∈ B` give points `(x,0),(y,0)` on `C`.

The formal family counts pin-circle pairs. The elementary argument below
also identifies this count with the count of distinct circles under these
geometric assumptions. `PinCircleInjective.lean` formalizes that bridge
and passed the same hosted check. The capacity hypothesis counts distinct
pin heights, not the number of pairs at that height.

Write `r(h)=4−h²`. For each natural number `k`, define the actual real bin

\[
 I_k=\left(3\cdot4^{-(k+1)},\;3\cdot4^{-k}\right].
\]

Suppose every bin contains deficits of at most `M` distinct active heights:

\[
 \#\{h\in\operatorname{fst}(F):r(h)\in I_k\}\le M
 \quad\hbox{for every }k\in\mathbb N.
\]

The verified final theorem is

\[
 \boxed{|F|\le4M|B|.}
\]

In Lean its root is `W15ColoredPins.binned_pin_circle_count`. Its final
assumptions are exactly the four geometric conditions and this actual-bin
occupancy condition. Neither a bin-assignment function, a coloring, a rank
function, a contact relation nor a multiplicity bound is assumed.

## Complete mathematical proof

### 1. A contact in the physical window

The checked center-elimination identity gives

\[
 (x^2+h^2)(y^2+h^2)=4h^2.
\]

Its positivity consequences are

\[
 0\le x^2,y^2\le r(h),\qquad
 \max(x^2,y^2)\ge q(h):=h(2-h).
\]

For `1 ≤ h < 2`, one has `r(h)>0` and
`q(h)≥r(h)/3>r(h)/4`. Thus every counted pair `(h,C)` has a blue contact
whose squared coordinate is in the fixed half-open window

\[
 W_h=(r(h)/4,r(h)].
\]

For distinct pins whose deficits satisfy `r(h)≤r(g)/4`, these windows are
disjoint: membership in both would give
`r(g)/4 < x² ≤ r(h) ≤ r(g)/4`.

### 2. Actual bins exist, including their endpoints

The range `1 ≤ h < 2` implies `0<r(h)≤3`. The Archimedean power lemma
therefore supplies a natural number `k` with
`3·4^{−(k+1)}<r(h)≤3·4^{−k}`. A boundary value
`r(h)=3·4^{−k}` belongs to bin `k`; it is excluded by the strict lower
endpoint of bin `k−1` when that previous bin exists.

The implementation chooses one valid bin for every active height. It does
not need a separate uniqueness proof: membership in the chosen actual bin
already ensures that the occupancy bound holds for assigned-bin fibers.

If `i+2≤j`, a deficit in bin `j` satisfies

\[
 r_j\le3\cdot4^{-j}\le3\cdot4^{-(i+2)}
   <r_i/4.
\]

The last inequality uses the strict lower endpoint of bin `i`. Consequently
different bins of the same parity give a strict factor-four gap.

### 3. Finite ranks construct at most `2M` colors

For each assigned-bin fiber, use its equivalence with `Fin fiber.card` to
give distinct ranks to its elements. Capacity makes every active rank less
than `M`. Give height `h` the color

\[
 (\operatorname{bin}(h)\bmod2,\operatorname{rank}(h))
   \in\{0,1\}\times\{0,\ldots,M-1\}.
\]

Two distinct active heights with the same color have different bins: if
their bins were equal, equality of ranks would identify the heights. Their
bin parity is equal, so their deficits have a factor-four gap. Their
physical windows are disjoint.

The implementation defines ranks in `ℕ`, with an arbitrary value outside
the finite active set, and proves `rank<M` only on that set. This avoids
silently demanding an inhabitant of `Fin 0`. When `M=0`, the capacity
condition forces every assigned fiber, hence the active family, to be
empty. The same proof gives `|F|≤0` without a separate nonempty assumption.

### 4. Charge and count within each color

Choose one blue contact in `W_h` for each pair `(h,C)`. Inside one color,
disjointness of windows means that a fixed blue coordinate can be charged
by circles belonging to only one pin. Through that fixed pin and fixed
blue point there are at most two unit circles. The latter is an actual
geometric fact proved in the frozen foundation using Mathlib's
two-circle-intersection theorem, applied to the circles of possible centers.

Thus one color contributes at most `2|B|` pairs. Summing over at most `2M`
colors gives `|F|≤4M|B|`.

## The sharper bound at one pin

`W15SinglePin.fixed_pin_circle_count` proves the additional conclusion

\[
 \#\{(g,C)\in F:g=h\}\le|B|
\]

for every real `h`. This statement only needs active heights to be at least
one; it does not need their upper bound or bin occupancy. In the fiber at
`h`, each circle has at least two distinct blue incidences, while each blue
point belongs to at most two circles through that pin. Mathlib's finite
bipartite double-counting theorem gives

\[
 2\,\#\{(g,C)\in F:g=h\}\le2|B|,
\]

and cancellation proves the claim. This is the pin-weight bound needed by
the separate density-preserving extraction work owned by the lead agent.

## Exact remaining obstruction

The bin bound becomes ineffective when a positive fraction of active pins
has comparable deficits in one bin. Such a configuration can have `M`
proportional to the total number of pins, leaving a quadratic-scale bound.
The theorem proves that dispersed deficits have a small total contribution;
it does not give a bound improving with the number of comparable-deficit
pins. A dense configuration could also live entirely in that remaining
regime while its common deficit scale tends to zero.

After the rescaling `r=εa` and `x²=εs`, the exact contact map tends toward an
additive reflection as `ε→0`. Approximate additive examples explain why
uniform estimates need care, but do not create exact unit-circle
incidences. The separate associator certificate rules out one exact
role-identified pattern; arbitrary planar or perpendicular configurations
do not automatically supply that identification. Neither observation fills
the remaining comparable-deficit gap.

## The separated-window coefficient is asymptotically sharp

The following explicit construction is a mathematical result in this note;
it is not yet a kernel-checked declaration. It shows why one cannot improve
the separated-window count from `2|B|` to `|B|` for all such families.

Choose any positive number `t` of distinct heights with deficits separated
by a factor four, for example `r_i=4^{-i}` and
`h_i=√(4−r_i)` for `i=0,...,t−1`. All these heights lie in `[1,2)`.
Write `q_i=h_i(2−h_i)` and choose `0<s<min_i q_i`. Put

\[
 t_i=\frac{4h_i^2}{s+h_i^2}-h_i^2.
\]

Direct algebra gives

\[
 t_i-q_i=\frac{2h_i(q_i-s)}{s+h_i^2}>0,
 \qquad
 r_i-t_i=\frac{4s}{s+h_i^2}>0.
\]

Thus `s<q_i<t_i<r_i`, and `t_i` belongs to the pin's disjoint window
`(r_i/4,r_i]`. The numbers `t_i` are pairwise distinct. Take

\[
 B=\{-\sqrt{s},\sqrt{s}\}\cup
   \bigcup_{i=0}^{t-1}\{-\sqrt{t_i},\sqrt{t_i}\}.
\]

This set has `2t+2` elements. For each `i` and each of the four sign choices
`x=±√s`, `y=±√t_i`, let the unit circle have center

\[
 \left(\frac{x+y}{2},\frac{h_i^2+xy}{2h_i}\right).
\]

The defining relation
`(x²+h_i²)(y²+h_i²)=4h_i²` verifies directly that this circle contains
`(x,0)`, `(y,0)` and `(0,h_i)`. For example, its squared distance from
the pin is

\[
 \frac{h_i^2(x+y)^2+(h_i^2-xy)^2}{4h_i^2}
 =\frac{(x^2+h_i^2)(y^2+h_i^2)}{4h_i^2}=1.
\]

The analogous blue-point calculation uses
`h_i²(x−y)²+(h_i²+xy)²` and gives the same numerator. At one pin, all four
circles are distinct because their first center coordinates are
`±(√s+√t_i)/2` and `±(√t_i−√s)/2`, four different numbers.
Different pins already give distinct pin-circle pairs.

Hence `|F|=4t` and

\[
 \frac{|F|}{|B|}=\frac{4t}{2t+2}\longrightarrow2.
\]

The planar set consists of the `2t+2` blue points and `t` distinct positive
height pins, so it has exactly `3t+2` points. The construction gives `4t`
pin-circle pairs. In this height range their circles are also all distinct,
by the following elementary fact. Its count is linear in the total number
of points. It gives no quadratic construction and no counterexample to
Erdős 104. It isolates an exact
limitation of the separated-window charging constant. Taking one pin also
realizes four circles on four blue points, so the separate one-pin bound
`|F_h|≤|B|` is sharp.

### Why pair count equals distinct-circle count in this height range

If a unit circle with center `(u,v)` contains a blue point `(x,0)`, then
`(x−u)²+v²=1`, so `v≤1`. If the same circle contained two distinct vertical
pins `(0,h),(0,g)`, subtracting their squared-distance equations gives

\[
 (h-g)(h+g-2v)=0.
\]

Thus distinctness implies `h+g=2v≤2`. When `h,g≥1`, this forces
`h=g=1`, a contradiction. There is at most one such active pin on a circle.
Consequently projection `(h,C)↦C` is injective on every family satisfying
the displayed geometric assumptions. The standalone `PinCircleInjective.lean`
contains `high_pin_eq_of_common_circle`, `circle_projection_injOn` and
`card_image_circles` in namespace `W15PinCircleInjective`; all three passed the hosted
check. Its frozen SHA-256 is
`3af7f11898b934f25fac70bf88066992df80324057f4059944ded81df3f4bc1c`.

## Source and runner provenance

Both new artifacts copy the frozen `SeparatedPins.lean` body with only
import lines and `#print axioms` commands removed, then append their own
bridge. `colored-pins-provenance.json` and `single-pin-provenance.json`
record the original source hash, copied-body hash, bridge hash and inherited
provenance. The source snapshots are frozen after successful verification. The lead
archives the complete hosted command receipts, outputs and axiom audits.
These are research-helper checks, not an upstream acceptance receipt for
the full Erdős 104 theorem.

The initial local bin check used an inherited timed `communicate(input=...)`
wrapper. Retrying that operation with `input=None` can leave unconsumed
source bytes unsent, so a stalled attempt from this wrapper is not evidence
of a Lean tactic or proof failure. That attempt exited with timeout code 124 after 901.06 seconds, with empty
stdout and stderr; its runner reaped only its own isolated child process
group and released the compile lock at 07:25:47 UTC. Its source changed
after the independent hosted result authorized the exact rank correction;
the failed raw receipt and this explanation are preserved in
`receipts/colored-pins.attempt-01*`. Future local wrappers pass an
immutable seekable source snapshot as stdin and poll only output. The
independent hosted check has a single source-input operation and therefore
does not share this retry issue.
