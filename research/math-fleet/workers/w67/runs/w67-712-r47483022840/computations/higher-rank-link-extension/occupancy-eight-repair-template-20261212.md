# Eight-repair template: exact infinite restricted regimes

Scope: q=k+2, k>r>2, equal fibres; all mixed repeated-label children are missing. In the flat version all repeated-label children are missing. Repairs are r-subsets; their complements cover every pair of labels. The recursive version fills each fibre as in the preceding seven-repair proof.

## Construction
Use eight complement-block coordinates, numbered 0 through 7. Represent a label by a nonempty bitmask of the complement blocks containing it. Take the masks (148,49,193,168,88,102,146,15) with multiplicities (2,3,3,3,3,4,2,4). All 64 ordered mask pairs have nonzero bitwise intersection. There are 24 labels; every coordinate has degree 10 (verified by direct summation). Thus every pair of labels is covered by a complement block, and its complementary repair has size 14. Repeating the multiset a times gives q=24a, r=14a, eight repairs. The eight repair sets are distinct (the incidence rows are distinct), but distinctness is not needed for sufficiency.

The prior seven-repair necessity 4q>=7r excludes seven or fewer because 96a<98a. Therefore t_min(24a,14a,2)=8 for all integers a>=1. Padding labels outside all repair sets preserves pair coverage (put new labels in every complement); trimming repair sets preserves coverage as well.

## All-rank residual extension
Write r=14a+b, 0<=b<14. In addition to a full blocks use the residual submultiset of the 24-label block specified in the accompanying receipt. Exhaustive enumeration of the 57600 submultisets gives minimum residual sizes within this template
g=(0,3,4,6,7,9,11,13,14,16,18,20,21,23).
Every residual complement-of-coordinate has size >=b, so trim the eight repairs to rank r. Consequently for every q>=24a+g(b) with q>=r+3 we have t_min<=8. If also q<7 floor(r/4)+f(r mod 4), f=(0,3,4,6), then the previous seven-repair theorem (in q<2r) excludes <=7, giving exact t_min=8. The replay validates the residual witnesses and counts all such parameter pairs through rank 280. The minima g are only within the stated submultiset template, not a universal eight-repair necessity.

## Density
By recursive filling as previously proved, d(k,r)>=r!*(choose(q,r)-8)/(q^r-q), with q=k+2 in the above regimes. In particular this supplies a closed restricted optimum at (k,r)=(24a-2,14a), a>=1, and exact rational certificates for the recursively filled template. It is not an exact unrestricted Turan density or a claim of global catalogue improvement. The construction was found by heuristic local search, but its validity is proved by the explicit incidence data and independent finite replay; no claim of literature priority or exhaustive eight-repair classification.

Replay: node occupancy-eight-repair-template-20261212.js. Equivalent JavaScript executed directly in connector runtime.
