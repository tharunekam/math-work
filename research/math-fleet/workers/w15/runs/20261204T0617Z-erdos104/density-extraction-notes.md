# Density-preserving finite extraction

`DensityPreservingBins.lean` passed its first hosted check at source SHA-256
7bfa51400f7f9de03cf6e9fbf1f63f4d7667c1b396925670acb7519a7eb74268.
All three declarations passed with standard axioms only. Run47288310281
failed only because a separate ColoredPins draft had an elaboration error.
It does not assert the unrestricted circle conjecture.

For a finite index set A, real weights w_i <= N, N > 0, and delta >= 0,
assume sum w_i >= delta*|A|*N. The good set G consists of indices with
w_i >= delta*N/2. The pointwise inequality

    w_i <= N*1_G(i) + delta*N/2

shows |G| >= delta*|A|/2. Every subset S of G retains the lower sum bound
sum_{i in S} w_i >= (delta/2)*|S|*N.

The final theorem assumes, explicitly, that each subfamily T has a bin k
with sum_{i in T} w_i <= 4*|{i in T : bin(i)=k}|*N. This follows from a
4*M*N geometric theorem once maximum bin occupancy is attained. Apply it
to G: the selected bin S has |S| >= delta*|G|/8 >= delta^2*|A|/16 and
retains density delta/2. No sign assumption on arbitrary weights or upper
bound delta <= 1 is needed by the finite argument; geometric counts satisfy
those stronger natural conditions.

The remaining integration must supply this bin budget from the concrete
ColoredPins theorem and the upper weight bound from SinglePin. The exact
bin-width, perpendicular-support, and height restrictions remain material.
