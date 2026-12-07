# A necessary logarithmic band for the spacing of an exceptional progression

Keep all the high-second-word hypotheses of [RepeatedSecondWordBlocks.md](RepeatedSecondWordBlocks.md), and let w=1+2^r+⋯+2^((k−1)r), k≥2. A remaining candidate must have r≥15 and

    log₂ d − log₂ r − 21 < r < 96[1020+20 ceil(log₂(d+1))].

The preceding paper excludes d≥2,000,000 r2^r for every r, giving the first inequality and all r≤14. For the other direction, every cell boundary from a marked start, a doubled start, or a pair sum is a multiple of r up to 2(k−1)r. After intersecting with [0,d) there are at most 2k cells, rather than the general quadratic bound. [ModuloTwentyOneExposure.md](ModuloTwentyOneExposure.md) proves the exposed length ≥d/4, with arbitrary final zero padding. With E=1020+20 ceil(log₂(k+1)) the net area is therefore at least R[d/8−d/24−2kE−336]. Since d>(k−1)r≥kr/2, the condition r≥96E yields 2kE≤d/24, leaving enough area for d≥2^26; smaller d are already covered by the prior cardinality theorem. Finally k≤d. This is a necessary region for unresolved progressions, not an exhaustive proof on that remaining band.
