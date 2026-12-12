# Compressed square-leaf integration check

This packet prepares a strict Lean check of leaf 3 from the complete exact
3/8 rational square certificate. It proves only that leaf's conditional
statement. No Lean compilation, kernel verdict, whole-donor theorem, or
registered stock acceptance is claimed by source generation.

The input is `compression/alpha-3-8-sos-common-grid.json`, SHA256
`977f46ed716f665459aeb2e9f92d0bbd3fb72d6d2f933bd9067c45155be58e80`.
The two archived full-packet rational reviews are referenced by exact hash in
`generation-receipt.json`. This generation checks the selected leaf's exact
capacities and polynomial decomposition afresh; it does not repeat either
full-packet checker.

## Exact scope

The weights are arbitrary nonnegative real weights on the original 13-vertex
mask-24574 donor, in source-label order `[1,2,3,4,5,6,7,8,9,10,11,12,14]`.
All 20 maximal independent sets have mass at most 3/8 of total mass. The
alternate-heavy set `{1,2,3,4,5,6,7,9}` has at least half the total mass.
All seven signed ancestor inequalities for this actual leaf remain explicit.
There is no ordering or symmetry premise.

The conclusion supplies a nonnegative weighting dominated by the original
weights, with exactly half their total mass and ordered edge energy at most
one twenty-fifth of the square of total mass. Four nonzero square terms enter
the nonnegativity decomposition. Their signed integer normals are not added
as capacity constraints or theorem premises.

`contract-input.json` records all graph edges, independent-set masks and seven
branch rows for an independent literal statement. The expected-type check
must state those premises and the conclusion without the candidate's `Good`
or facet aliases. It should then close with the candidate `cell` theorem.

## Reproduction and isolation

Run `python verification/erdos128/session-82f0/q-prototype-compressed/generate.py`
from the repository root. The script verifies both generator pins, the packet
hash and the two prior review hashes before emitting the two modules.

The generated modules are `E128Session82f0.QPrototype.Definitions` and
`E128Session82f0.QPrototype.Cell`. A frozen verification request must stage only
this compressed version; the historical uncompressed prototype has the same
module names in a different source directory. The 9/25 D1 modules, all QFull
modules, and both shared generators remain untouched.

The resulting Definitions module is 4,461 bytes and the Cell module is
33,786 bytes. The historical uncompressed Cell is 83,025 bytes. This is a
coefficient-size improvement for a conditional integration check, not a
single-file proof of the full donor theorem.

Original graph, certificate method, and donor work remain credited to
W9061604, W160, W17, @AmfixXx and @sanchan. The explicit-square generator
extension and this check belong to session `sess-20261211-2255-82f0`.
