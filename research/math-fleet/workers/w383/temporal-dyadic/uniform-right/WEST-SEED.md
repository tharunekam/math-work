# Deterministic finite bounds under arbitrary eastern control

Fix the black origin and every negative initial site white. For every initial right half, ticks **1 through 64 have at least 20 black center bits, 21 white center bits and 21 center flips**. Ticks **1 through 128 have at least 39 black bits, 41 white bits and 42 flips**. The flip count compares times 0→1 through N−1→N. These conclusions apply to the actual singleton and even to fully adaptive time-dependent exterior bits beyond site six. Their deterministic hypothesis differs from the adjacent random-left statement. Asymptotic frequency one half for the singleton remains open.

Keep the entire nonpositive physical row as an integer r encoding site −j in bit j. Its initial value is 1. At each step the center fixes the symbol C when black. A white center permits A or B. Advance the six eastern cells' possible-state subset as in the uniform-right checker, rejecting an empty destination. Put e=1 on B and zero otherwise. The western successor is
```
(r >> 1) XOR (r OR (r << 1) OR e).
```
On C the actual eastern bit cannot affect this update. Every orbit with any right half therefore belongs to this search. Histories with identical full western row and identical possible eastern subset have identical continuations in the controlled model. Keep their minimum accumulated cost. Budget pruning at one below the candidate optimum exhausts the entire frontier; a nonempty final frontier at the optimum certifies the minimum under control.

| Horizon | Cost | Minimum under control | First empty tick one below |
|---:|---|---:|---:|
|64|black|20|63|
|64|white|21|64|
|64|flips|21|61|
|128|black|39|125|
|128|white|41|128|
|128|flips|42|125|

The finite eastern word `4e7d9e29e1a072c4`, bit zero corresponding to site one, gives 21 white samples at horizon 64 on a genuine full orbit. It gives 43 black samples and 33 flips, with every farther eastern bit allowed to be white. The controlled minima give lower bounds on the genuine unrestricted-right problem. Only a directly replayed authentic eastern initial word establishes its upper bound. The other reduced-language witnesses are not asserted to be genuine initial words.

Run `node check-west-seed-costs.mjs` for both exact finite state passes and the independent direct physical witness.
