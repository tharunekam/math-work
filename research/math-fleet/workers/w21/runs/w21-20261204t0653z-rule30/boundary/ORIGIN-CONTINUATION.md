# Which west-only energy witnesses can come from the true seed?

This note separates one genuine singleton invariant from two controlled
half-line examples. It does not prove or refute eventual center periodicity.

Encode cell `-(j+1)` as bit j of `X`. With current center bit `b`, the
next western row is

    F_b(X) = (X >> 1) xor (X or ((X << 1) or b)).

Thus `F_b(X)>>1 = J(X) = (X>>2) xor ((X>>1) or X)`, independently of
b. Since J commutes with every right shift, all wall-controlled paths obey

    X_(s+n) >> n = J^n(X_s).

This is proved mathematically by induction, stripping one low bit per
tick. The formula constrains a *specific phase* of the surviving high
bits. It is stronger than just their period.

The actual singleton gives `X_9=445`, and J cycles on
`445,400,444,401` in that order. Consequently the top nine western bits
at every age `9+n` equal the phase indexed by `n mod 4`. Every exact
profile recurrence `J^q(X_(9+n))=X_(9+n)` therefore has `4 | q`.
Eventual periodicity of the center is **not known** to imply this kind
of full-profile recurrence. At age 120 the forced nine-bit value is 401;
the particular 120-bit energy witness below gives 400. Thus this witness
cannot be the actual west row at age 120. Ages 0 through 8 do not
distinguish it by the same transported prefix test.

`ControlledHighPrefix.lean` contains a proof attempt for the general
transport, canonical bit-to-cell interpretation, nine-bit phase, period
divisibility, and finite rejection. Canonical Lean checking is pending.
The sponsor module Rule30DrivenLeftComplexity already develops the
actual western integer encoding and injection recurrence at its own
toolchain. No priority claim is made for the encoding or causal transport.

## What the controlled witnesses do and do not establish

Let `Y=1040339709325262448634734442822280035`. The previous certificate
shows four white-wall returns append eight low bits to Y, and all black
checks needed for six-return admissibility hold. This defeats uniform
strict descent by the specified nonnegative parity-window energies on
arbitrary western profiles. A stronger restriction is to require an
initially empty west, initially black center, true western evolution,
and the forced next center whenever the current center is black.
`ORIGIN-WITNESS-CERTIFICATE-v1.json` supplies a complete control word
reaching Y at age 120 in this left-only relaxation.
`OriginReachabilityWitness.lean` attempts the resulting uniform no-go.

That particular control history cannot be realized with even one
eastern cell: at ages 7 and 8 it requires neighboring bits 1 then 0
during white centers, contrary to the update `b' = b OR e`. This
does not rule out different histories. In fact a strip consisting of
the full western half, the center, and four genuine eastern cells,
all initialized from the singleton, reaches Y at age 120 and has
alternating centers from ages 120 through 138. The bit just outside
the strip is free. An exact driver, one bit for each of 138 updates,
least significant bit first, is

    0x250022214848882114000085400000088

Positive histories for one through four eastern cells were replayed
against literal integer-position cell sets. The longer 138-tick
certificate covers every return used in the six-return strict-descent
contradiction. It shows why a restriction using only four eastern cells
cannot, by itself, eliminate the energy witness. The original singleton
has no such free exterior driver.

Exhaustive prefix-pruned reachable layers with five, six and seven
eastern cells do reach Y at age 120 with black center, but are empty at
age 122 when alternating centers are imposed. Eight eastern cells already
force the incompatible nine-bit prefix at age 9. The negative finite-strip
layer results are Python computations, not kernel-checked Lean theorems.
The analytic age-9 singleton rejection does not rely on those searches.

`origin_reachability_v2.py` implements the left-only search;
`strip_origin_witness.py` additionally evolves the finite eastern strip.
The earlier inverse exploration in `origin_reachability.py` stopped at
its explicit resource limit and supplies no negative conclusion.
`strip-origin-certificate-v1.json` binds the controls, counts, and exact
age-9 prefix comparison. A theorem excluding unbounded actual periods
would have to use more than the eventual fate of this one profile.
