# No polynomial parametrization of degree at most two for specimen 323's marked plane

Every putative 27-point plane P1 of bare specimen 323 contains nine points of affine rank six in F₃⁷. The plane has trivial translation stabilizer. Its nonzero ordered difference multiplicities are therefore 0, 1 or 3. The six fixed geometric triples used in the fitting calculation come from 18 of the original signed directions. The full placement tests may use all 109 original directions.

A degree-at-most-two map on F₃³ with this image is injective. Translate its argument to arrange that its zero value occurs at the origin. It factors linearly through the nine nonconstant linear and quadratic monomials. The rank of that linear map equals the affine span dimension of its image. These ranks can only be six or seven. The rank-seven proof is given in RANK-SEVEN-QUADRATIC-PARAMETRIZATIONS.md. The following completes the remaining rank.

Write the monomial coordinate space as V⊕W with V the three original variables and W the six quadratic coordinates. A rank-six image has a three-dimensional kernel K. If its projection to V has rank p=0, the parametrization is already a quadratic graph over V, excluded by ALL-AMBIENT-QUADRATIC-GRAPHS.md.

For p≥1 fix the projected p-space U by a linear change of input basis. Write K₀=K∩W. It has dimension 3−p. Given U and K₀, the subspace K is uniquely specified by a linear map U→W/K₀. An input translation by t adds the map u↦Q(u+t)−Q(u)−Q(t) modulo K₀, with Q the vector of six homogeneous quadratic monomials. The code row reduces this linear translation action and hence represents its cosets exactly. The stabilizer of U acts on K₀, and the subgroup preserving both acts linearly on the remaining map parameters, modulo translations. Enumerating its orbits gives the following count. When p=3, adjacent swaps, a sign change and one shear generate GL₃(3). For p=1 and 2 the full stabilizer of the selected U is enumerated explicitly. Orbit masses multiply the size of the parameter orbit, the translation orbit, the K₀ orbit, and the number of choices of U (13,13,1).

| Horizontal rank p | Kernel count | Parameter orbits | Noninjective | Some difference occurs ≥4 times | Some difference occurs twice after the ≥4 test | Remaining kernels |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 11,594,583 | 176 | 3,504,891 | 5,337,852 | 2,739,204 | 12,636 |
| 2 | 279,419,868 | 1,244 | 103,543,596 | 157,876,290 | 17,999,982 | 0 |
| 3 | 387,420,489 | 1,402 | 151,544,277 | 229,052,772 | 6,823,440 | 0 |

The 678,434,940 mixed kernels plus the 33,880 pure quadratic three-spaces account for all 678,468,820 three-dimensional subspaces of F₃⁹. The 12,636 remaining mixed kernels form one affine input orbit. Its representative is spanned by integer-encoded monomial rows `7291,27,2268`, with feature coordinates in the order x,y,z,x²,xy,xz,y²,yz,z² and least-significant trit first. Independent enumeration of the 303,264 affine parameter transformations gives a 24-element stabilizer, as required by orbit–stabilizer.

Now use the three disjoint equal-sum triples of physical anchors as in the rank-seven proof. The lone rank-six shape contains 3,120 eligible unlabelled partitions. All assignments of the nine physical labels, modulo that stabilizer, give 171,288 orbits. The forced signed lines of the shape are incompatible with the known anchor joins for 170,544 of these. Another 636 have dependent proposed anchor bases. Each of the final 108 fixes the affine map onto the physical hyperplane completely. Every one omits a required join of a point with an anchor. No exterior point flags are needed for this final elimination.

Consequently the marked plane P1 of bare specimen 323 **cannot be the image of any total-degree-at-most-two vector polynomial F₃³→F₃⁷**. This includes arbitrary polynomial parametrizations and requires neither an ambient projection that recovers the parameters nor a planar-function assumption. A possible extension of specimen 323 would require a different 27-point set. MO 460505 remains open.

## Reproduction

In a checkout containing this directory STUDY, run:

```sh
node "$STUDY/classify-rank-six-veronese-kernels.mjs" 1 rank1.json
node "$STUDY/classify-rank-six-veronese-kernels.mjs" 2 rank2.json
node "$STUDY/classify-rank-six-veronese-kernels.mjs" 3 rank3.json
node "$STUDY/fit-unique-mixed-rank-six-quadratic-shape.mjs" final.json
```

The per-kernel-orbit masses and outcomes are in mixed-rank-six-veronese-kernels-1.json, mixed-rank-six-veronese-kernels-2.json and mixed-rank-six-veronese-kernels-3.json. The final anchored count is in unique-mixed-rank-six-shape-obstruction.json. The rank-seven and graph studies in this directory supply the other two cases of the proof.
