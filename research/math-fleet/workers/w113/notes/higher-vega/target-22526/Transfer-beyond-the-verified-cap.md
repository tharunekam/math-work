# Transferring strict half bounds to nearby capacities

Write m(w) for the least unordered edge energy of a half of a normalized nonnegative weighting w on a finite simple graph. If v is another such weighting and h is their total variation distance, then whenever h≤1/2,

    m(w) ≤ m(v) + h(1−h)/2.

Indeed let s be a minimizing half for v, and truncate its coordinates to w. This loses mass d≤h and cannot increase the energy. Add a nonnegative vector f of mass d within the remaining box of w. The cross contribution is at most d(1/2−d). The unordered energy within f is at most d²/2, since each edge is one pair of distinct vertices. Thus the increase is at most d(1−d)/2. This function is increasing for 0≤d≤1/2. The argument is independent of the graph order and of any host theorem.

Apply this to the two remaining price cones on original support 22526. Set c=19/50. At either original flag the weight of I is the maximum independent weight. Let a be the mass of I at the minimum-mass normalized generator u for that flag. It is 23/65 for flag 2 and 16/45 for flag 34. If w has independence mass z>c and lies in this cone, the weighting v=(1−λ)w+λu with λ=(z−c)/(z−a) is on the previously certified section at mass c. Its total variation distance to w is at most λ. The independent replay of that section gives a margin δ below 1/50. Put z*=(c−2δa)/(1−2δ). For c≤z≤z* one has λ≤2δ, so the minimum unordered half energy stays at most 1/50−2δ², strictly below 1/50 even at the closed upper endpoint.

| Original price flag | Previously verified margin δ | Extended independence cap z* |
| --- | --- | --- |
| 2 or its physical reflection | 35517/1999996000 | 24699133709/64997561395 |
| 34 | 219851/2500000000 | 21371482384/56240106705 |

Together with the remaining 79 previously certified price representatives, this yields the weak sparse-half inequality on all arbitrary normalized capacities with independence number at most 24699133709/64997561395 on mask 22526. For either declared difficult flag the stronger strict inequality holds throughout its own larger interval. For any single capacity, the same transfer estimate applies using its actual total variation distance to any verified strict capacity; it can certify points beyond the displayed uniform caps. The authentic prior numerical source is b3236bfc4b12ce00b4b1e26013a713a41495583e, and the 79-representative original forest is 26f7d9052e119e49bcc571f22cf4a3a3ab1aa181.
