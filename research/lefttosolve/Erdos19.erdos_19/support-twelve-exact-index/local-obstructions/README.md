# Local obstructions to cyclic twelve-colorings

The support-twelve census contains 61 configurations that admit a proper twelve-coloring and exclude the cyclic rule on their two-point lines. Two independent finite checks give a short explanation for every attempted cyclic labeling.

* For 36 configurations the graph of eligible opposite-label pairs has no perfect matching. Lean's `E19CyclicShadow.all_36_exclude_raw_charts` proves that none of the 36 listed mask sets admits a cyclic chart, for every choice of the distinguished color. The proof translates a raw chart so that the missing point has label zero, constructs its required matching, and then checks the finite graph.
* The remaining 25 configurations have 1,170 eligible matchings in total. In 4,488,660 of their 4,492,800 normalized labelings, one large line has no available color. In each of the remaining 4,140 labelings, two intersecting large lines have the same unique available color. Only configurations 316, 350, and 1032 realize the second obstruction. Their counts are 684, 864, and 2,592 respectively. Indices refer to the frozen 8,931-configuration census. The 61 exclusions occur at ranks seven through ten.

Run `python3 replay-local-clashes.py` with a C++20 compiler. It rebuilds two independent enumerators, checks their counts separately for each configuration, and verifies the totals. Run `LEAN=/path/to/lean python3 replay-empty-shadows.py` with Lean 4.33.1 (819816b2). The script builds the ten core-only modules from source, checks every reported declaration's axiom list, and uses a temporary build directory. Neither run requires Mathlib.

The general twelve-colorings of these configurations are in the preceding census. The restrictions examined here concern colorings in which each ordinary pair receives the sum of its two point labels modulo 13.
