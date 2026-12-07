# Twelve price regions suffice for the remaining mask-22526 problem

Take the original twelve vertices in order (1,2,3,4,5,6,7,8,9,10,12,14). A local class mask has its least significant bit at physical site 1. Let $I$ be mask 668, $a=w(I)$, and $h=19/115$. On the parent price cones in this note $I$ is a maximum-weight independent set. The original reduction and the low-$a$ proof leave flags 2, 32 and 34 with $19/50\le a\le 2/5$. Reflection identifies 2 and 32.

For a list $R$, write $P(R)$ for the whole closed region where $w(g)\le h$ for every mask $g$ in $R$, within the specified flag and independence range. A sufficient remaining list is as follows. Every entry denotes a full convex region, with arbitrary combinations of its generators allowed.

| Price flag | $R$ |
|---|---|
| 2 | 320 |
| 2 | 3, 2048 |
| 2 | 12, 256 |
| 2 | 32, 1024 |
| 2 | 1, 144, 2048 |
| 2 | 8, 256, 2048 |
| 2 | 32, 256, 512 |
| 34 | 1024 |
| 34 | 2048 |
| 34 | 128, 320 (the reflection gives 257, 512) |
| 34 | 12, 128, 256 (the reflection gives 24, 256, 512) |
| 34 | 128, 256, 512 |

The statement is a reduction of the full arbitrary-weight task. The remaining twelve representatives in this table still require a proof. Irredundancy concerns each list of seven closed regions before physical reflection. Each region has a rational point outside all the other members of its list. This does not imply that twelve is a lower bound on the number of cases for other methods.

## Exact coverage

The earlier physical census at fe6c751983ec831fd75215e76c728ca144047805 identified all 21 maximal complete pentagon blow-ups. Every possible class floor exceeds $2/15$ only for six cores on flag 2 and three cores on flag 34. The physical thick-pentagon theorem at ab193554dc168e53c14ac59281f02310ee8cff73 supplies a sparse half wherever any of these cores has all five classes of weight at least $h$. We cover the closed complement of the corresponding open sets by requiring at least one class of weight at most $h$ in each candidate.

There are 17 distinct class masks on flag 2 and 11 on flag 34. An independent verifier enumerates all 131,072 and 2,048 Boolean threshold assignments, respectively. It enforces implication along inclusion of masks. The elementary threshold disjunction gives 40 and 13 closed regions. For each region the recorded rational primal and dual attain the minimum possible largest class subject to $a\ge19/50$. Every original region is nonempty. Next, per-region rational affine bounds imply containment in lists of 15 and 8 regions.

For removing a region $P(R)$ from either list, a point outside every other region would make some class large in each one. The finite Boolean verifier checks that each possible pattern forces one of the positive class lists $T$ in the packet. For every $T$ the packet gives nonnegative $u_g$ for $g\in R$, a nonnegative number $b$, and a convex vector $y_g$ supported on $T$. It verifies on every original generator that

$$
\sum_{g\in T}y_g w(g)\le d+\sum_{g\in R}u_g w(g)-ba,\qquad
d+h\sum_{g\in R}u_g-b(19/50)\le h .
$$

Hence at least one member of $T$ has weight at most $h$. This prohibits all the proposed counterpatterns, including at the weak boundaries. The program also validates matching rational primal optima and the individual exclusive points. The 256,449 affine comparisons run on all 1,087 and 1,348 original homogeneous source rays. The flag-34 stabilizer preserves original adjacency, owner, region and full generator set. It exchanges precisely the two displayed pairs.

## Two strictly solved sections

On flag 34 let $I_1=\{3,4,5\}$ (local 28) and $I_2=\{8,10\}$ (local 640). Whenever either $w(I_j)\le19/115$, the source-bound physical half has unordered energy strictly below $1/50$. The high-$a$ dependence in both exact packets runs from $19/50$ to $44/115$. The previously authenticated weak/strict bounds over $a\le19/50$ are in b3236bfc4b12ce00b4b1e26013a713a41495583e. These two sections are subregions of the original price cover.

| Small class | Clipped vertices | Original physical half rules | Unordered vertex pairs | Certified upper bound |
|---|---:|---:|---:|---:|
| $I_1$ | 4,244 | 19 | 9,007,890 | 95,219,887,489 / 4,761,000,000,000 |
| $I_2$ | 3,869 | 15 | 7,486,515 | 8,578,345,483 / 428,918,490,000 |

A rule assigns one half to each true convex generator by filling a physical vertex order up to half mass, optionally switching between two orders according to their self energies. Interpolating assigned half vectors along the same convex weights as the capacities stays feasible by linearity. Each packet gives a probability distribution on those rules. Exhaustive integer bounds for every mixed vertex pair bound the expected energy at every interpolation, so at least one interpolated physical half satisfies the bound. The independent program reconstructs the actual generator sets by cutting the original cone, verifies all capacities and masses, and checks every polarization in bounded-size integer blocks.

Run `python verify_deficient_cover.py` and `python verify_high_price_sections.py` beside the pinned original ray, core and lottery data. The respective reference outputs are `deficient-cover-replay.json` and `high-section-replay.json`.
