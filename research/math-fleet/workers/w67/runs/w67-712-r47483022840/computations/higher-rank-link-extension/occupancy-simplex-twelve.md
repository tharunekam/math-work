# Rank twelve simplex occupancy cover

Apply the exact cyclic-orbit construction and independent bounded-composition verifier in occupancy-capacity-twelve-rank-eleven.js with argument 12. Partition vertices into twelve asymptotically equal fibres. Declare the selected rank-twelve occupancy orbits missing. Each composition of 13 into twelve coordinates has a dominated missing subcomposition of 12. The independent replay enumerates all 2,496,144 labelled parents, 16,224,936 bounded subpatterns, and 1,352,078 rank patterns. Multinomial weights sum to 12^12 = 8,916,100,448,256, of which 1,823,690,705,832 belong to the missing patterns. Hence the limiting density satisfies

d(13,12) >= 7092409742424 / 8916100448256.

For q=k-1 divisible by twelve, join q/12 copies with equal masses, allowing every mixed-block 12-edge. Every clique uses at most twelve vertices from each block. The missing mass is therefore (q/12)^(1-12) times the single-block missing mass, giving

d(k,12) >= 1 - 151974225486/q^11.

The classical coefficient is 11^11=285311670611. This is a strict improvement on that baseline for all positive multiples of twelve. The construction was verified twice by equivalent deterministic implementations in native Node.js. The separate capacity-thirteen rank-eleven attempt (twelve fibres, parent size fourteen) exceeded the local time limit; no result from that attempt is claimed. No global optimality, literature priority, or Lean verdict. Root IN_PROGRESS.
