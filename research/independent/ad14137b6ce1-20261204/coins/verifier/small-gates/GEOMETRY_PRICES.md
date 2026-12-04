# Four local gap-price replacements at height three

The four rows in `geometry-height-three-prices.json` replace the scalar-price rows at stages 17–19 and the 563,736-node search at stage 16. Stages 20 onward use the checked numerical inputs of `SHIFTED_HEIGHT_THREE.md`. All original suffix guards survive.

In each sliding interval of `d` consecutive sites, translate its nonempty sorted set of center coordinates so its first member is zero. This yields a strictly increasing set contained in `[0,d−1]`. Every difference between its members is a globally permitted difference. Within the local pattern the same positive difference can occur at most twice. To list all candidate patterns, start at `[0]` and try every strictly larger next integer below `d`. Reject a choice only when it has a prohibited positive gap to some earlier element, or creates a third pair at a gap already used twice. Adding one new point makes distinct gaps to its distinct predecessors. Induction on the pattern length proves completeness. Counting reflected orientations separately is harmless.

For an integer nonnegative price `λ(g)` depending on the gap, let `f(k)` be the minimum over all retained `k`-point patterns of the sum of `λ` over their unordered pairs. An empty bin has price zero and reward zero. For nonempty bins the exact integer upper reward bound is

```
U(b) = max(0, max_k (m b k − f(k))).
```

If a bin contains the actual center set `T`, its weighted coverage multiplied by `m` is at most `U(b) + Σ_{unordered pairs of T} λ(g)`. Every actual center appears in exactly `d` sliding bins. Each actual pair at gap `g<d` appears in exactly `d−g` bins, and globally at most two pairs realize that positive gap. Therefore a full cover of all `W` consecutive sites would require

```
mdW ≤ 2 Σ_(0<g<d) (d−g)λ(g) + Σ_b #{a : b_a=b} U(b).
```

Each frozen row proves a strict opposite integer inequality. The sliding-bin weight histogram is the exact one derived in `SHIFTED_HEIGHT_THREE.md`. Prices were proposed numerically. The verifier needs only the frozen nonnegative integers, an exhaustive bounded pattern enumeration, and exact integer arithmetic. At stage 16 it checks 1 singleton, 55 pairs, 73 triples and 3 quadruples. It retained no larger patterns.

| Stage | Window | Diameter | Coverage upper bound |
|---|---:|---:|---:|
| 16 | 2,850 | 320 | 2,837 |
| 17 | 3,550 | 420 | 3,526 |
| 18 | 4,800 | 420 | 4,767 |
| 19 | 5,900 | 512 | 5,849 |

The exact receipt compares all 41 archived room bounds against their replacements. The new stage-16 room is approximately 0.11730610, below the archived 0.11843771. Dimensions through 15 currently retain the archived positional checks, the largest of which visits 80,620 nodes.
