# The reflection equation for exchanged components

Let A be an integral component chart and δ the entry reflection [a,b;c,d] ↦ [a,−b;−c,d]. A second, exchanged component has chart gB with B=δ(A) in the projective group modulo n. In the first chart the global reflection has the form x ↦ hδ(x). If this reflection exchanges the two sets, then there are left stabilizer elements j of B and k of A satisfying

    h = g j,       h δ(g) = k,       g j = k δ(g)⁻¹.

Indeed hB=gB gives the first equality. Applying the reflection to gB gives hδ(g)A=A and hence the second equality. Only the single equality in the last display needs to be tested for a proposed relative position g. It retains all modular coincidences. The integral candidates for a left stabilizer of X are y x₀⁻¹ for y in X, because its value at x₀ determines it. Test every other image against the entire target chart up to sign using the entry-difference gcd. These tests permit a larger set than the actual stabilizer at any one n, so failure of the last displayed equality excludes the proposed exchange at every n≥1341.

The original placement screen for exchanged components can inspect all disjoint positions. Its optional coherent mode first applies this necessary equation, then checks the same simultaneous left marks. In six independently replayed charts at K=36 the common-reflection equation retains 299, 299 and 293 of 12,903, 12,903 and 12,347 positions when the individual right size is 34. At right size 35 it retains 85 positions in each of three charts with 1,759 or 1,761 disjoint positions. No post-screen rotation-and-translation witness occurs in any of the six checks. The unrestricted earlier results replay with the default arguments.

Run `node verify-exchanged-component-reflection.cjs` for the calibration. To invoke the new necessary condition over a full spectrum interval call `pairShard(inventory,start,end,true,true)`.
