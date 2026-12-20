# Controlling a finite Rule 30 strip with one western bit

On a strip of L two-track sites, keep the western first bit zero and choose the western second bit at each tick. Any complete initial state can be steered to any complete final state in **every prescribed time at least 2(4^L−1)**. This extends to any sequence of states at such equally spaced observations. If a fixed number of physical sites immediately west of the observed strip must also evolve by Rule 30, include them in the total width. The actual anchored first-wrap problem keeps the external second bit black; the signed center discrepancy remains open.

## The first-site action

Write the present pair as (a,b) and its western pair as (u,v). Its next pair is given by a′ = a XOR (u OR v) and b′ = b XOR (a′ OR v). Starting with the known western input, both formulas can be inverted successively from west to east. Each strip tick is a permutation.

Let G₀ and G₁ be the permutations with western input (0,0) and (0,1). They have identical effects on all sites past the first when given the same initial strip. On the first pair they produce (a,b XOR a) and (¬a,b XOR 1), respectively. Therefore D = G₁ G₀⁻¹ is a rotation of just the first site, (a,b) ↦ (¬a,b XOR ¬a). It acts as a four-cycle, and its square toggles just the first site's second bit.

Choose any first site x, and any desired boundary value b for the tail. A power of D moves x to (0,b) without modifying the other sites. One G₀ step leaves (0,b) fixed and applies G_b to the whole tail. Undo the first-site rotation. Thus the subgroup fixing any chosen first pair can induce both generators on the remaining strip. Induction on spatial length gives transitivity. All inverse permutations in the construction are positive powers of generators on the finite state set. The directed graph of the two inputs is therefore strongly connected. Paths to and from zero each need at most 4^L−1 steps. The zero state has a self-loop, providing every additional length required.

On a physical site whose own western neighbor determines its updates, white first bits at two successive times force both bits of that neighbor to be zero at the first time. Its second bit therefore stays fixed during that tick. The freely chosen bit belongs at the exterior of the controlled strip.

## Exact finite checks

| Sites | Maximum distance from zero | Maximum distance to zero | First exact length for every ordered pair |
|---:|---:|---:|---:|
| 1 | 3 | 3 | 3 |
| 2 | 6 | 7 | 7 |
| 3 | 9 | 9 | 12 |
| 4 | 12 | 12 | 15 |
| 5 | 16 | 16 | 18 |
| 6 | 19 | 18 | 22 |
| 7 | 22 | 21 | 25 |
| 8 | 25 | 24 | at most 49 |
| 9 | 28 | 28 | at most 56 |
| 10 | 32 | 31 | at most 63 |

Run `node verify-west-control.js` for both inverse compositions and the first-site rotation on all 1,398,100 states through width ten. The exact-length test propagates endpoint sets from every start through width seven and records a missing ordered pair one tick before the first full relation. WesternControl.lean supplies a separate formal statement of the two inverse identities, the first-site rule and connectivity of every finite length. The native verification receipt is pending.
