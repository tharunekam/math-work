# Five physical paths for an unrestricted Q7 upper cap

Rejoining low4 turns the six-port interface into five physical paths. A single circuit with free exit-to-source connections expresses exactly the existence of a covering by those paths, provided every contracted chain participates and node-skipping loops are absent. A physical solution must separately pass the exact pole and degree checks. The archived lower forests support six of the 120 possible physical terminal wirings.

## Ports and the low4 splice

Use the existing six-port labels. The original sources are low2, low4, up0.0, up0.1, up2.0, up2.1, indexed 0 through 5. The exits are sink, low1, low4, down1.0, down1.1, down1.2, also indexed 0 through 5.

Add the mandatory directed splice from E₂ (arrival at low4) to S₁ (departure from low4) **before contracting fixed chains**. Remove their terminal roles and keep both tagged vertices, their incident edges, and the splice. This is an identity connection through the same physical label 4. It has no reciprocal cost, consumes no additional high or low slot, and contributes no rational-pole coefficient. Adding an actual numerical edge 4→4 would be incorrect. Fixed-cycle and directed-degree checks still apply after the splice.

The physical source list uses original indices (0,2,3,4,5). The physical exit list uses (0,1,3,4,5). The two lists are different. The other low labels and all seven bulk-strand interfaces retain their original orientation. Cutting the splice after reconstruction restores the six-port map.

## Circuit equivalence

Contract all acyclic fixed chains including singleton vertices. Require each physical source to be its chain's head and each physical exit to be its chain's tail. Distinct sources occupy distinct components, as do distinct exits. A source and an exit can lie on the same component. Restrict each real arc to a residual tail and residual head of distinct components, and retain all required physical slot equalities.

Supply the selected real arcs and every non-self pair from a physical exit component to a physical source component to one circuit constraint. The virtual arcs are freely selectable. There are at most 25. Every source needs one virtual predecessor and every exit needs one virtual successor. In the described port construction, a source component has no real in-slot and an exit component has no real out-slot. Thus the circuit degree equations select a perfect exit-to-source matching of five distinct virtual arcs. Explicit virtual matching equations give the same requirement.

- Given any covering by five physical source-to-exit paths, cyclically order its five distinct paths and connect the exit of each to the next path's source. The resulting cycle visits every contracted vertex once. Paths are disjoint, so none of these virtual arcs is a self-loop, including when a physical path consists of one already-complete contracted component.
- Given a spanning circuit, cut its five selected virtual arcs. The remaining pieces are five directed paths covering every component, each from one physical source to one physical exit. Consecutive virtual arcs in the cycle give a one-component piece. Components with no terminal must also participate, and expanding each chain recovers its fixed physical edges. No source color, selected U, or physical path rank is required to express arbitrary routing.

Include every component ID in the model and forbid all skip loops. A wholly unmentioned vertex can be ignored by OR-Tools. If a required slot has no candidate, its exact-one degree constraint must remain infeasible. An already-complete Sᵢ-to-Eⱼ component forbids only the virtual self-loop joining its exit back to its own source. It can be joined to the other four paths in a cycle. Distinct exit components and distinct source components imply that no two different physical (j,i) pairs produce the same ordered virtual arc. Physical and virtual arcs also use disjoint tail classes at exits. [OR-Tools circuit semantics](https://github.com/google/or-tools/blob/stable/ortools/sat/cp_model.proto)

Low4 rejoining does not alter the two low-to-high bridge contributions, two high-to-low bridge contributions, frozen Q arcs, or high-only parity flow. The existing parity test on the physical upper sink and the common translation of the four fixed bridges therefore remains valid under its original hypotheses. Bounds previously derived from a particular six-port U cannot be applied to this unrestricted graph.

## Relation to the archived six-port maps

Let U be the permutation read on the split six-port graph. Rejoining E₂→S₁ merges two separate paths exactly when U(1)≠2. If U(1)=2, the path starting at the departure from low4 returns to its arrival, creating an isolated physical cycle after rejoining. Conversely every valid five-path upper cap contains the low4 splice exactly once on one of its paths. Cutting it splits that path in two, produces six covering pieces, and uniquely identifies U.

For a given split U with U(1)≠2, order the physical sources by I=(0,2,3,4,5). Then the physical route starting at original source i ends at original exit

```
W(i) = U(1)  if U(i) = 2
W(i) = U(i)  otherwise.
```

There are 600 such split permutations and 120 physical permutations. For each physical permutation, choosing which of its five paths passes through low4 determines one of exactly five distinct split lifts. These are combinatorial labelings and do not assert the existence of five geometric caps.

The 30 archived compatible split maps have a stronger projection property. Across the 120 physical wirings, exactly six have all five lifts in the archive. The other 114 have none. In physical source order (low2, up0.0, up0.1, up2.0, up2.1), the six rows below list physical destinations using the **original exit indices**.

| low2 | up0.0 | up0.1 | up2.0 | up2.1 |
|---|---|---|---|---|
| 0 | 3 | 4 | 1 | 5 |
| 0 | 3 | 5 | 4 | 1 |
| 0 | 4 | 3 | 5 | 1 |
| 0 | 4 | 5 | 1 | 3 |
| 0 | 5 | 3 | 1 | 4 |
| 0 | 5 | 4 | 3 | 1 |

Equivalently W sends low2 to the high sink and an up2 strand to low1, and its permutation must be even in the physical source order above and the physical exit order (sink,low1,down1.0,down1.1,down1.2). These conditions select exactly six physical maps. This result uses the pinned 30-map file with SHA-256 `905e92e56799c4f74e45531053dcb9712ee544dcde6f9938e5a982da20985c3e`.

For the specified four bridges, setting the sink offset z=s+10 makes low2's outgoing bridge terminate immediately at the high sink. The low2 path cannot pass through low4, so U(0)=0. There are 24 remaining physical permutations and four possible locations of low4, yielding 96 split permutations. Equivalently, among the 5! permutations with U(0)=0 one removes the 4! having U(1)=2. Six of the 24 physical permutations are supported, with all four permitted lifts each, giving exactly 24 supported split permutations out of 96. This fraction is a count of wirings. An optimization run may favor particular geometries and need not sample them uniformly.

A candidate outside the six physical rows still requires exact scrutiny as a physical upper cap and has no complete set of 48 lower witnesses in this archive. A candidate inside them still must be split and checked against the exact six-port record origins and all 48 complete permutations.

## Optional parity check

If a later model wishes to impose just the physical sign condition, denote the selected virtual exit-to-source permutation by V. Walking once around the circuit induces the five-cycle V∘W on source indices. A five-cycle is even, so V and W have equal sign. Restricting V to even matchings is exactly equivalent to requiring an even W under the one-circuit constraint. For every even W any cyclic ordering of its five physical paths gives an even V. This refinement is optional and would narrow the unrestricted physical-cap search.

The counts were checked by enumerating the 720 permutations and projecting all 600 satisfying U(1)≠2 against the pinned map set. No upper-cap solver was run for this review.

The projection can be reproduced from the workspace root with the following Python code.

```python
from collections import Counter
from hashlib import sha256
from itertools import permutations
from pathlib import Path
import json

raw = Path("allowed-upper/allowed_maps.json").read_bytes()
assert sha256(raw).hexdigest() == "905e92e56799c4f74e45531053dcb9712ee544dcde6f9938e5a982da20985c3e"
archived = {tuple(u) for u in json.loads(raw)}
sources = (0, 2, 3, 4, 5)

def splice(u):
    return tuple(u[1] if u[i] == 2 else u[i] for i in sources)

def archived_physical(w):
    inversions = sum(a > b for i, a in enumerate(w) for b in w[i+1:])
    return w[0] == 0 and 1 in w[3:] and inversions % 2 == 0

all_split = [u for u in permutations(range(6)) if u[1] != 2]
assert all((u in archived) == archived_physical(splice(u)) for u in all_split)
for direct, counts in [(False, (600, 120, 30)), (True, (96, 24, 24))]:
    chosen = [u for u in all_split if not direct or u[0] == 0]
    fibers = Counter(splice(u) for u in chosen)
    assert (len(chosen), len(fibers), sum(u in archived for u in chosen)) == counts
    assert set(fibers.values()) == ({4} if direct else {5})
```
