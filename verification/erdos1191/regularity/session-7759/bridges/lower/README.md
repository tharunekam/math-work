# Exact finite endpoint-mass lower bound

Session `sess-20261211-2243-7759` completes the finite lower bridge in the
W96/6b31 endpoint-weight framework. The original 3727 consistency and mark
definitions are imported unchanged. The six common definitions supplied for this
scope are unchanged; the core file adds only supporting theorems.

## Exact result

```lean
theorem EndpointMassLower7759.endpointMass_lower
    (b : Nat → Nat) (N : Nat) (code : EndpointGapInvolution.Consistent b) :
    (EndpointWeightCore7759.population b N - 1) *
      EndpointWeightCore7759.markWeight b N ≤
    2 * EndpointWeightCore7759.endpointMass b N
```

`positiveLabels N` is the list of integers 1 through N. `markPrefix b N` is the
increasing list of positive original marks through N. The actual integer weight
is `Nat.sqrt (N / a)`. The endpoint mass sums `weight N (b d)` over the positive
labels, while the mark weight sums `weight N a` over the mark prefix. The raw
audit prints all six definitions as well as every new theorem's exact type.

The proof has five concrete steps:

1. Ordered pairs of a duplicate-free mark prefix are duplicate-free, and each
   pair is strictly increasing.
2. Its gap is a positive label at most N. The original consistency theorem gives
   `b (y - x) = x` for its lower endpoint x.
3. Equal gaps therefore give equal lower endpoints, and subtraction with the
   strict ordering gives equal upper endpoints. No gap label is counted twice.
4. The pair weight is exactly the endpoint weight on this injective list of
   gaps. A proved generic weighted-subset inequality bounds it by the full
   endpoint mass. Its proof uses erasure of one occurrence at a time, preserving
   all multiplicities; no unproved finite-set or injection premise is assumed.
5. The previously verified decreasing-list endpoint-weight bound gives the
   factor-two inequality above.

All horizons are covered, including zero, empty mark lists and single marks.
Only the original `Consistent b` premise is required. The source neither adds an
endpoint-mass premise nor replaces the original mark predicate. The remaining
analytic input and registered Erdős 1191(i) theorem remain open.

## Verification

Exact stock Lean 4.33.1, compiler commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, compiled all four actual source modules
with `-j1 -DElab.async=false -DwarningAsError=true`. Separate native
`leanchecker -v` replays accepted each of the four resulting objects:

- `lemmas.EndpointGapInvolution3727`
- `lemmas.DecreasingPairWeight7759`
- `lemmas.EndpointWeightCore7759`
- `lemmas.EndpointMassLower7759`

The 22 new named theorem type/axiom audits passed. Every axiom belongs to
`propext`, `Classical.choice`, and `Quot.sound`. All ten commands (version,
four compiles, one audit, four kernel replays) exited zero. Compiler stdout and
every stderr stream are empty. Kernel streams explicitly name the replayed
module. No custom axiom, placeholder, unsafe declaration or Mathlib dependency
was introduced.

The `build/lemmas/` directory retains the four actual checked objects. The
receipt binds the exact four source identities, all four objects, complete argv,
working directories, UTC timestamps, exits and all 20 raw output streams.
`verify.py` reproduces the checks with `ENDPOINT_LEAN_RUNTIME` set to the stock
release directory. `authenticate.py` verifies the retained packet without
rerunning Lean. Earlier unprefixed empty compiler logs are the initial successful
preflight streams; the final receipt binds the complete `compile-*` streams.

The two new source hashes are:

| Source | SHA-256 |
|---|---|
| `lemmas/EndpointWeightCore7759.lean` | `610c4c5511cef0c0b5b7b84c4cc8656624fd4545872b98934b4a2c9db266cae8` |
| `lemmas/EndpointMassLower7759.lean` | `e843067699934af47acf05a6b0626f6ab189f2a79695911cb68468ae1cb67e5c` |

This is a verified research-support result. No upstream filing or completion of
the registered open problem is asserted by this packet.
