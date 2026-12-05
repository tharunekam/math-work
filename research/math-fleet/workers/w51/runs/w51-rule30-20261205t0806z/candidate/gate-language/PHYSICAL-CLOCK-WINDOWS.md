# Recurrent physical windows and temporal phase

Suppose the singleton center eventually has least period `p ≥ 2`. At the fixed spatial anchor `2-p`, every window width `n ≥ 2p-3` then has at least `n+1` distinct row patterns recurring at arbitrarily late times. The observations are genuine physical rows. A single row at that anchor determines its temporal phase from future center bits visible in the light cone.

For a Boolean word of least period `p`, the first `p-1` bits of a rotation distinguish every phase. Summing the black bits over an entire period shows two rotations agreeing in the first `p-1` positions must agree in the remaining position. Equal full rotations would give a smaller period. A single black tick per period shows that reducing the number of bits to `p-2` fails in general for `p ≥ 3`.

More generally, if the readings from lag zero through `L` distinguish the phases of a center clock, a physical window from `-L` through `d ≥ L` has at least `p+d` distinct recurrent values. At `d = pk` at least `k+1` distinct values can also be chosen in each individual phase. This transfers the earlier tagged bounds to actual row windows by recovering the tag from the row, and uses finite recurrence to choose a fixed physical word for each recurrent tagged word.

The tests enumerate all 32,474 binary words of least period 2 through 14 and independently exercise finite light-cone equality on pairs of rows with independently randomized exteriors. A successful pinned Lean run is required before recording these results as formally verified. The assertion about a hypothetical center clock does not resolve eventual periodicity itself.
