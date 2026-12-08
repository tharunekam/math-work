# Clustered orientation codes with variable radial budgets

This refines RADIAL-MULTIPLIER.md and allows small weighted support distances, arbitrary correlated orientation choices and different multiplier bounds. All claims are research-only.

For a fixed pin a=alpha_s u of nonzero norm budget U=N(u), partition B into distinct-word components B_t with N(v)<=T_t for v in that component. If a point admits multiple words, assign it to just one; the estimates do not need uniqueness of its representation. For distinct t,t', let d_u(t,t') be the product of primes where t and t' differ and p does not divide U. Form a graph on the words, making an edge when d_u(t,t') <= T_t T_t'. Define a word to be good when N(w/gcd(w,u))>4T_t, where w is the product of oriented factors of t opposite s. In particular s is not good.

The cross-component proof in RADIAL-MULTIPLIER.md, retaining the exact deleted prime set rather than bounding it by U, proves: if two actual distances from different components agree, then d_u(t,t') divides N(v)N(v'), hence their words are adjacent. The within-component proof gives injectivity for every good word, including nonunit pins. Therefore for any independent subset I of good words,
 K >= sum_{t in I} |B_t|.
Taking the maximum gives a weighted independent-set bound; alternatively random ordering of the induced good-word graph and selecting each vertex earlier than every neighbor gives
 K >= sum_{t good} |B_t|/(1+deg_good(t)).
This inequality counts actual pinned distances. It permits a growing number of low-separation neighbors if their weighted contribution is small; it does not supply an upper bound.

## Exact clustered experiment
Two three-prime blocks [29,37,41] and [101,109,113], plus p=5. Use the same four omission pairs per color as in the previous experiment, but both orientations at 5 in each cluster; variable full disks assigned by cluster, deduplicate actual coordinates deterministically. This is outside the globally separated code theorem: the paired words in each cluster have distance 5, and multipliers can supply additional valuations at this prime. Every mixed pair is covered in both large blocks. For all pins in both colors, compute exact good-word tests (Gaussian divisibility), graph nonedge label-disjointness and maximum weighted independent-set bound by enumerating all 256 subsets; compare with complete actual distances. The archived script constructs all coordinates from prime norms and recounts distances in both directions via two integer formulas. The actual palette gcd is 1 in all cases. Cross-component label overlaps, if observed, are counted, not silently assumed absent. For unit pins a graph with one adjacent word pair per cluster already gives at least half of the opposite color; the experimental radii and finite scopes are not claimed optimal.

This result is ordinary mathematical reasoning plus exact computation. It is not a root proof or a new kernel receipt. The next open case is a dense weighted ambiguity graph with many small support distances and enough actual, not merely permitted, cross-component collisions.
