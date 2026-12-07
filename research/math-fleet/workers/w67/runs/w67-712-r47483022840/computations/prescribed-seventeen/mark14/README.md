# Order seventeen with pair codegree fourteen

The sharp ordinary maximum is **399**. The old family is word zero in the 8-type E275 catalogue on fifteen vertices. Vertex 0 is the sole old outsider to the marked pair, and its spokes to vertices 1,2,3,4,10 appear in both root links. Every other old pair has exactly one root colour. The independent physical replay checks all 2,380 four-subsets of the completed seventeen-point family. Its edge masks encode triples by summing binary vertex bits, with marked pair {0,1}.

## Upper bound

For an arbitrary candidate, take its fifteen old vertices, with outsider z, q ordinary old edges and maximum independent-set size α in the old link at z. The rooted single-outsider cover bound gives E≤choose(14,2)+28+q+α = 119+q+α. This is the only marked structural inequality used, and is independent of the checked catalogues. Its generic finite Mathlib proof has the W67 live-comparison receipt at 95b0b310e1efb5cc703aa30802e76bd6756e80b2.

The ordinary upper bound on fifteen is 275. Among the complete E273/E274/E275 catalogues all 355,680/4,200/120 vertex links respectively have α≤6/6/5. A split-half maximum-independent-set calculation verifies the full histogram of independence number and ordinary degree for each catalogue. When α≤8 these finite caps give q+α≤280.

For α≥9 choose nine independent neighbours O and place the other five old vertices besides z in R. Write x_i for the number of old edges off z containing i vertices of O; write u and v for the z-link edges of types RR and RO. There are no OO edges in the z-link. Thus q=x0+x1+x2+x3+u+v and v≤45.

* x0≤7 since every four-set of a five-set contains at most three ordinary triples.
* In the 360 five-sets consisting of z, two vertices of O and two of R, count all incidences with their ordinary triples. Dividing their total upper bound of 2520 by four gives 2x1+x2+9u+8v≤630.
* The five thirteen-sets obtained by dropping z and one vertex of R contain at most 174 edges each. Counting incidences gives 2x0+3x1+4x2+5x3≤870.
* Dropping z leaves at most 220 edges, so x0+x1+x2+x3≤220.

Take three copies of the first inequality, one of the second, one of the third, four of the last, and add v≤45. This gives 9q≤2446, hence q≤271. In particular q+α≤280 for α=9. For α≥10, all choose(α,2) pairs in an independent set are unavailable to z's link, so q+choose(α,2)≤220+91=311. As α increases from ten this gives q+α≤276. The cover bound now gives E≤399 in every case.

`node verify.js /path/to/math-work` reconstructs the full roster check and exact witness using the Git objects in inputs.json. The Node witness and the finite arithmetic are supplied as separate Lean modules. Native computations have completed. The target-toolchain compiler receipt for these new modules is recorded separately when available.
