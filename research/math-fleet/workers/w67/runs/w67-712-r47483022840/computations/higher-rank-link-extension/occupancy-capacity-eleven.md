# Capacity-eleven cyclic occupancy certificates

W67 independent repeated-fibre lower strand. Put q=11, k=12. For each listed rank omit an r-edge iff its fibre multiplicity is a cyclic rotation of a literal seed in the accompanying JS. Every labelled 12-occupancy contains one of these omitted rank-r subpatterns, as verified exhaustively by the independent labelled deletion replay (no rotation canonicalization in the replay). This excludes every 12-clique with arbitrary fibre sizes. Equal fibre size L gives missing density tending to P/11^r where P is the sum of multinomial weights of distinct missing patterns, computed using sequential binomial factors. All integer arithmetic is exact in the JS safe range.

|rank|P|P/11|lower d(12,r)|
|---:|---:|---:|---:|
|7|334345|30395|1741166/1771561|
|8|4951221|450111|19037060/19487171|
|9|88057079|8005189|206353692/214358881|

Additive joining gives d(k,r)>=1-C/(k-1)^(r-1) for positive multiples of 11 of k-1, with C=P/11. More generally, combining capacities with known coefficients yields their capacity-weighted average at equal per-capacity mass. Discovery used seven deterministic randomized weighted greedy trials per rank, then independent exhaustive labelled replay. No global optimum, literature priority, exact root value or Lean verdict is claimed.

## Cofinite joining consequences

Write Q=k-1. The capacities 8,9,10,11 generate every Q>=24: each integer 24 through 31 is a sum of three such capacities, then add 8 inductively. Therefore at rank seven the coefficient is <=33223 for Q>=24. Capacities 9,10,11 generate all Q>=36 (36..44 using four capacities, then add 9), hence rank-seven coefficient <=30395 and rank-eight <=472281 for Q>=36. Capacities 10,11 generate all Q>=90 (90..99 using nine capacities, then add 10), hence rank-eight coefficient <=458294 and rank-nine <=8670121 for Q>=90. At multiples of eleven the coefficients in the table apply directly. All are lower bounds of the form 1-C/Q^(r-1).
