# A sufficient condition for a proportional pivot class near a five-cycle

Let a finite undirected triangle-free graph have nonnegative vertex weights of total mass one. Fix a labelled induced five-cycle `c_0,...,c_4`. The class `X_i` consists of vertices with precisely the two cycle neighbors `c_(i-1),c_(i+1)`. Write `y_i` for its mass. Every remaining vertex is bad and has at most one neighbor on the literal cycle. Let `e` be the total bad mass and assume `y_i+y_(i+2) ≤ 2/5` for every i. These inequalities hold for the Vega H1 hypotheses because the two classes together form an independent set.

An extra twin is a member of some `X_i` outside the five literal vertices. Define `C_0` as the unordered cross-edge weight from bad vertices with no literal cycle neighbor to extra twins. Define `C_1` for bad vertices with one literal neighbor. Each cross-edge weight is the product of its endpoint weights. If

```
75 e² + 30 C_0 + 15 C_1 ≤ 2 e,
```

there is a bounded fractional half of ordered edge energy at most `1/25`. The verified capacity-rounding lemma then yields a feasible mask and pivot at the same threshold. The statement of this sufficient condition and its derivation here are mathematical prose. The companion JavaScript checks its finite incidence arithmetic and examples.

## Feasibility

The classes partition the good vertices, so their masses sum to `1−e`. The five pair inequalities imply `1/5−e ≤ y_i ≤ 1/5+e` (the class clipping lemma). If `e=0`, each class has mass exactly `1/5`. Fill two nonadjacent classes and half of a single class adjacent to exactly one of them. Its total mass is one half, and its ordered energy is at most `2(1/5)(1/10)=1/25`. The strict independent-set inequalities in H1 themselves exclude `e=0`, since summing the five strict pair inequalities would give `2<2`.

If `e>0`, nonnegativity of the cross terms gives `e≤2/75`. Consider ten assignments. For each `i`, fill `F=X_i∪X_(i+2)`, and use pivot class `P=X_(i+3)` or `X_(i+4)`. Let `h` denote its unique adjacent full-class index. Let `B` contain every bad vertex adjacent to neither of the two full literal vertices. Put `z=mass(B)`, `r=1/2−mass(F)−z` and `t=r/y_p` for the pivot index `p`. Then `r≥1/10−e≥0`, while `r≤1/10+2e≤1/5−e≤y_p`. Thus taking full capacity on `F∪B` and fraction `t` on `P` gives total mass one half with all capacities respected.

## Energy and its mean

The good-good part of ordered energy is at most `2r y_h`, since only the endpoint class meets the pivot class by edges. The bad-bad part is at most `z²`. Let `z_p` be the mass of selected bad vertices adjacent to the literal pivot. For such vertices all pivot-class interactions are bounded by `2r z_p`. All remaining bad-good interactions go from selected bads to extra twins. For full classes this follows from the selection rule. For the pivot class it follows because the literal pivot is excluded from the remaining neighbors.

Average over all ten assignments. A zero-neighbor bad vertex is selected ten times, and any particular extra twin occurs in a full or pivot class six times. The average ordered contribution from these remaining edges is at most `(6/5) C_0`. A one-neighbor bad vertex adjacent to literal `c_q` is selected six times. It has no neighbors in `X_(q-1)∪X_(q+1)`, since those vertices share `c_q` with it. For an extra twin in `X_q` there is no remaining uncharged contribution. Its class cannot be full when the bad vertex is selected, and a pivot-class contribution was already bounded by `2r z_p`. For either other class `X_(q±2)`, the extra twin can be full twice and pivot once in a selected trial. The contribution from these edges is at most `(3/5) C_1`. The bound uses `0≤t≤1` and holds for incomplete edges between adjacent twin classes.

The same incidence count gives `mean(z)≥3e/5` and `mean(z_p)≤e/5`. The ten-assignment algebra gives `mean(2(1/2−mass(F)) y_h)≤1/25+3e/25`. Since `y_h≥1/5−e`, `r≤1/10+2e` and `z≤e`, summing the bounds yields

```
mean Q ≤ 1/25 + 3e/25
         − 2(1/5−e)(3e/5) + 2(1/10+2e)(e/5) + e²
         + (6/5) C_0 + (3/5) C_1
       = 1/25 − 2e/25 + 3e² + (6/5) C_0 + (3/5) C_1.
```

The stated condition makes this mean at most `1/25`. At least one assignment has the required energy.

## Exact replay

Run `node c5-proportional-pivot-criterion.js`. It reconstructs the 41-edge Vega graph, enumerates all 158 induced cycles and checks the multiplicities for each actual bad-to-extra edge in all 1,580 assignments. It then uses integer arithmetic on two explicit weight vectors outside the previously considered literal-pivot regions. With integer weights `a/S`, multiply the displayed condition by `S²` and replace `e` with the unnormalized integer bad mass `E`. The right side becomes `2 E S`. The receipt gives both sides, all ten exact rational energies, and a sparse half for each example.
