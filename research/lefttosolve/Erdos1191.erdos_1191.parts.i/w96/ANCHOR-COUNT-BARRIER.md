# How many anchors can give a critical-scale obstruction?

Let F be an m-point Sidon prefix, D its old positive differences, and S a set of r ≥ 1 distinct anchors in F. In a consecutive future window J of W positive integers lying strictly above F, retain candidates x for which x−S misses D. Use the further constraint that distinct selected candidates must give disjoint gap sets x−S. The following bound applies to this well-defined relaxation of full Sidon extension:

$$
  \max |E| \;\ge\;
  \frac{\max\{0,W-r\binom{m}{2}\}}{1+r(r-1)}.
$$

In fact the numerator can be replaced by the actual number of individually retained candidates. Each anchor excludes at most |D| points because x−s is injective in x. If two retained points x,y have intersecting gap sets, then y−x = s'−s for some distinct anchors s,s'. For fixed x there are at most r(r−1) such y. Greedily choosing a vertex and discarding it and all its neighbors therefore constructs a family of the displayed size. The disjoint translates need not constitute a full Sidon extension: future internal differences can still collide, and anchors in F outside S have not been imposed.

For an arbitrary constant c>0 and window width W ≥ c m² log m, take any r=o(log m). For all large m the numerator is at least W/2, whereas 1+r(r−1)=O((log m)²). Thus compatible configurations for these cross-gap tests have size at least a constant times m²/log m, which is greater than any fixed multiple of m for large m. This remains true for r ≤ c log m, since r binom(m,2) ≤ W/2 at that threshold. An obstruction that requires only a bounded or sublogarithmic number of additional anchor translates, and uses the other old points solely for their previously consumed gap labels, cannot rule out a rank doubling in such a window. Simultaneous tests using many more anchors, actual within-window differences, or candidate positions pruned by all of F fall outside this estimate.
