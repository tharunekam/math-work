# Chained double-circle contractions contradict the diameter rank gap

Write δ=D/L−1, where L is the second-largest distance, and normalize L=1. The induced matching of size three in the two primary graphs gives 0<δ≤2/√3−1. Every input side of a recorded double-circle inequality is at most 1. Thus every output side y satisfies y≤2δ/√3. If this side is an input in another inequality x≤δ(y+z)/√3, then

    x ≤ δ(1+2δ/√3)/√3 < δ.

Indeed δ<1/5 and (1+2/(5√3))<√3. On the other hand, for any side x=vw whose endpoints have different diameter neighborhoods away from v,w, choose a point t with |vt|=D and |wt|≤L, or with v,w interchanged. Then the reverse triangle inequality gives x≥D−L=δ in normalized coordinates. These two inequalities contradict each other. Only the diameter neighborhood of the terminal output needs to distinguish its endpoints. A mutual pair of contraction inequalities is a special case; one directed link suffices.

In the nine-cycle-plus-leaf primary diagram this excludes **all 28** common-center-compatible profiles with exactly one old penultimate chord. The seven other profiles already contradict the common-center obstruction. Consequently that primary diagram needs at least two old penultimate chords if outsiders omit the penultimate length. For the path it removes **126 of 177** profiles with two old penultimate chords. This does not close the path or the nine-cycle-plus-leaf diagram. The accompanying code tests the directed chains and distinct diameter neighborhoods against the actual labelled diagram. The earlier two-short-chords JSON enumerates the profiles of these two slices.
