# Checking the moving signed-gap bound

The proof uses the common-height signed packing inequality in MovingSignedPacking and MovingSignedScaleCount. Both modules passed the pinned Lean 4.33.1 kernel. The independent translated-envelope estimates in MovingSignedEnvelope also passed locally. The following finite scale argument is being checked against those prerequisites.

Given a starting rank b and t positive, use u=b·2^(8t), common height H=u³, and scales m_j=4u·2^j for 0≤j<2t. Their squared scales have total at most H. Triple uniqueness gives H≤f(2m_j) after translation. A doubling of f(4m_j) provides the remaining value bound used by the signed-cell construction. The modules connect the number of these good doublings to the number of scales with a large actual gap.

- MovingSignedGrid and MovingSignedRanges prove the geometric and counting statements about the grid, including its containment in [b,b·2^(24t)].
- MovingSignedIndexPacking specializes the previously verified signed packing to any chosen subset of the doubling indices.
- MovingSignedPeakBound combines the counting theorem with an upper bound on all normalized gaps. Its conclusion is 4t≤u₀+w·162G whenever 36·32G≤2^u₀ and 144·32G≤2^w. This gives G log(2+G)≥c·t uniformly in the row and the initial rank.
- MovingSignedPeakFrequency assumes a cubic deadline f(i)≤(d(i+1))³. With 36·216d³≤2^u₀ and 144·216d³≤2^w, it produces at least (4t−u₀)/w−162G doubling scales with an actual gap exceeding G(i+1)² in the scale's interval. Taking G of order t gives linearly many scales with linear-size normalized gaps. Each particular rank belongs to at most two of the half-open scale intervals [b+2m_j,b+8m_j), so this also counts distinct ranks up to a factor two.

The checked positive first-moment bound at the smaller cube-root threshold has a separate seven-module receipt in moving-growing-threshold-and-signed-budget-check.json. A single large gap at the linear scale, even many such gaps, does not by itself establish a positive first-moment bound at that threshold. Both statements are necessary conditions on possible solutions to the original Erdős problem.
