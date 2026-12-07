# Two complete families of higher-dimensional physical pole fibers

For each of the original unrestricted Vega16 pole representatives 296–300, every physical weighting above every extreme ray of either of the two following projections has a half of unordered energy at most 1/50.

* The joint projection retains T0,T1,T2 and all eight exterior site weights.
* The owner projection retains T0,T1,T2, their three prices w11,w9,w13 against I=27136, the mass of I, and the mass of the opposite independent pole neighborhood.

Here T0, T1, T2 are the sums on core sites {0,1,2}, {3,4,5}, {6,7}. After normalization to total weight one, the fibers can have dimensions five and eight, respectively. Both maximum dimensions are attained in every listed representative. Region 301 has a separate whole-cone proof.

| Rep | Joint extreme fibers | Owner extreme fibers | Largest owner fiber, in original physical vertices |
|---|---:|---:|---:|
|296|253|53|326|
|297|142|21|326|
|298|459|50|461|
|299|128|21|326|
|300|429|50|441|

The verifier reconstructs the original cones and all their physical extreme rays. For both projections it checks that every original ray satisfies the supplied projected inequalities and every extreme ray they define has an original lift. These two containments establish equality of the proposed and actual projected cones. In particular a physical capacity vector above an extreme ray is a nonnegative sum of just the physical generators projecting to that ray. The complete fiber, including physically different distributions of each core mass, is their convex hull after normalization.

Each certificate table assigns a physical half selection to every original generator of the fiber. Its construction chooses an exterior pole and fills core sites in a given order, or uses the best pole selection on that generator as specified in the numerical certificate. For a capacity represented as a convex combination of original generators, use the same combination of their assigned selections. It remains feasible and has the required mass. If the certificate uses several tables, consider their selected edge energies with the supplied positive integer multiplicities. Exact bilinear expansion on every pair of original generators bounds their weighted mean by 1/50, so some table works. This argument covers all interior points of the fiber, even if different decompositions are possible.

The joint calculation covers 1,411 fibers by 99,838 polarized integer inequalities; the owner calculation covers 195 fibers by 679,117. Nine joint fibers and thirteen owner fibers use mixtures; the rest require one table each. The largest mixture has five tables. Modular rank provides the reported dimension lower bound, and the kernel dimensions of the rank-eleven and rank-eight projections provide the corresponding upper bounds.

Run `node verify-pole-extreme-fibers.mjs` with pole-fiber-certificate.json and the original pole-physical-skeleton-input.json and pole-aggregate-proof.json in this directory. The output equals pole-fiber-replay.json. The unrestricted interior where both projected points are nonextreme remains open for representatives 296–300.
