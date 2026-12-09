# Independent mathematical review of the C90 finite degree-cover lemma

**Pass for the stated C90 exclusion.** `ExactTileC90.noDegreeCover` rules out every cover of the residual directed slots at width 90, original core at translation 0, outgoing sink 10, and the specified midpoint-47 crossing quartet, using signed integral T/G/H tiles. Every physical cap in this family would induce such a degree cover. The exclusion therefore applies to every routing in this family. The review covered the mathematical source and the recorded compilation evidence. The reviewer authored the hosted verifier and did not author the Lean proof.

## Correspondence to the physical cap

I compared the eight ordered `bulk` edges and eleven ordered `core` edges in the compiled Lean bytes directly with `Q` and `M` in `triage-upper/port_filter.py`. The negative core endpoints denote the four fixed low bridges. They cannot remove a nonnegative high slot on the opposite shore. The required crossing arcs are exactly `22→25, 26→21, 28→19, 46→1`. All have doubled midpoint 47. Their signed spans are `3, −5, −9, −45`; their reciprocal sum is zero.

For the outgoing shore use the first endpoint of each directed Q edge, and for the incoming shore use the second. The raw high offsets are `u = 90 − endpoint − 8 − 8j ≥ 0` for integers `j ≥ 0`. This is exactly Lean's test that `90 − endpoint − u` is a positive multiple of eight. The largest possible raw offset is 99. I checked both raw sets against the physical frontier function. Removing the appropriate directed endpoints of the core and quartet, then removing the sink 10 on the outgoing shore alone, leaves **68 outgoing and 68 incoming slots**.

For each signed half-span `d`, a tile at integer center `p` and nonzero signed integer scale `k` uses the edge `p−kd → p+kd`. Lean's T, G and H lists match the physical basis `(2,−3,−6)`, `(1,−2,−3,−6)` and `(−6,7,14,−21)`. Each list has distinct entries and zero reciprocal sum. A physical tiling thus covers each free directed slot once and induces Lean's `chosen` predicate, including its disjointness condition. Dropping cycle and routing restrictions only enlarges the possible degree covers in the theorem.

## Exhaustion and contradiction

The Lean statement quantifies over arbitrary integer centers and scales. Every shape contains −6, so the endpoints `p+6k` and `p−6k` of an included arc must both lie in `[0,99]`. This gives `12|k| ≤ 99`, hence `1 ≤ |k| ≤ 8`. At a specified source or target slot the incident half-span determines the center exactly. The proof uses this derived bound and exhausts all three shapes.

I independently enumerated ordered pairs of free outgoing and incoming slots for the first directed arc of each shape, recovered the center and scale from that pair, and tested every directed slot of the resulting tile. This reproduced 228 T, 202 G and 37 H legal tiles and the four incident lists below. In the table each pair gives `(center, signed scale)`.

| Required slot | Every possible containing tile | Consequence |
|---|---|---|
| Outgoing 1 | G(37,−6) | Forced |
| Outgoing 2 | T(32,−5) | Forced |
| Outgoing 6 | T(30,−4), T(24,−3) | T(30,−4) conflicts with the forced T(32,−5) at incoming 22, forcing T(24,−3) |
| Incoming 3 | T(21,3), T(27,4), T(33,5), G(21,3) | In that order they reuse outgoing 15, outgoing 19, incoming 18 and outgoing 30 from the already forced tiles |

These are conflicts between distinct geometric tiles on the same directed shore. No solver status enters the exclusion. Other widths, quartets, cores, additional shapes and arbitrary neutral HH families fall outside this Lean statement. Any inference about padded widths separately requires the Q-extension argument. The all-`n` MO316208 theorem remains open.

## Archived kernel evidence

I compared the 5,993-byte local proof with the artifact's byte-identical copy, SHA-256 `a3be2a2ca4826ce1624763b7047974e0dfdbb5d65316330555c9ea4e6b313f81`, Git blob `c5c9c480a8485f69442f24ece7508bf55c6e7012`. All 14 member digests listed by the 15th member, `SHA256SUMS`, matched. GitHub reported success on attempt 1 at event `1559fbeb091f45201d32dcd3edcfca01f04eb10d`. Its 6,184-byte artifact has SHA-256 `1f8ca37f0911084a6386e49d16e234260650e4e35d01a5c42ca35fff4f8e05b3`. [Compiler job](https://github.com/tharunekam/math-work/actions/runs/47442495123/job/145423542876) · [Artifact 15898893731](https://github.com/tharunekam/math-work/actions/runs/47442495123/artifacts/15898893731)

Lean 4.33.1, revision `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, compiled the proof with exit 0 in 4.831 seconds. Its independent audit file type-checked `∀ chosen : ExactTileC90.Tile → Prop, ¬ ExactTileC90.DegreeCover chosen` with exit 0 in 0.265 seconds. The raw message at `Audit.lean:6:0` reports exactly `[propext, Quot.sound]`. The raw research verdict SHA-256 is `169fe9c7b8ebeed9e2acecd3506a78ef5802a482b4ec49ac09c4d4e0b146b99d`. Its finite-lemma check is true. Canonical MO316208 and publication readiness are both false.

To reproduce the archived integrity and finite-certificate comparison from the packet root, run

```sh
(cd cap-review/kernel-47442495123 && sha256sum --strict --check SHA256SUMS)
cmp cap-review/ExactTileC90.lean cap-review/kernel-47442495123/ExactTileC90.lean
python3 cap-review/exact-tile-C90-check.py | cmp - cap-review/exact-tile-C90-certificate.json
```
