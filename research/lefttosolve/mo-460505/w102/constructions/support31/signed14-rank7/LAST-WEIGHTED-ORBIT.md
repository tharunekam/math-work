# Fourteen-residue rank seven: one weighted orbit remains

This continues RESIDUE-HOST-CAPACITY.md, under the same conditional regular 2187-point translation hypotheses and histogram (weight 2:2, 3:17, 4:7, 5:5). The individual-residue capacity screen left 393 of 1596 assignments. Weighted equivalence and a point-level hyperplane covering certificate exclude 372 more, leaving 21 equivalent assignments and just one weighted representative: graph14-4.json representative index 3 (zero-based), with the two weight-two columns at indices 7 and 8. This does not yet exclude the histogram-rank pair.

## Weighted equivalence

For graph forms, the generator is [I|O] and a signed permutation of the seven positive coordinates acts on all columns. Normalize each column projectively. For each source form use its first negative column, of weight four in the ordinary Hamming sense, as anchor. Enumerate all coordinate permutations sending its four nonzero positions to the four nonzero positions of any target negative column of Hamming weight four. Choose signs there to send it to the target, and all eight free signs on the remaining positions. Whenever the complete normalized negative-column set equals that of a target form, retain the resulting permutation of negative coordinates. Map the two weight-two positions under this permutation. This gives 12 weighted assignments equivalent to (graph4,2,7,8) and 21 to (graph4,3,7,8).

For kernel forms, both pure-block lines are normalized to e=(1,1,1,1,1,1,0). The 72 stored isometry representatives correspond to the quotient e-perp/<e>, modulo the positive group S6 times the two signs on coordinate six (zero-based). Build the complete lookup of 103680 quotient isometries from the 72 representatives and the 1440 positive precompositions. On the negative block apply all 1440 analogous coordinate maps, recover the normalized representative from the lookup, and map the two low-weight coordinate indices by the inverse permutation. All 360 surviving kernel assignments are equivalent to (kernel,9,7,8).

The independent verify-orbits.py does not rely on the quotient normalization algebra: for each of the 360 kernel witnesses it actually transforms the complete fourteen-coordinate code by the given positive and negative signed permutations, and compares canonical row-reduced echelon forms over F3. It separately checks the 33 graph witnesses by direct column-set equivalence and weight preservation. Each of the 393 residual assignments appears exactly once. All therefore lie in the three stated weighted equivalence classes.

## Hyperplane covering certificate

For each fixed weighted residue cap R, let X be the projective points other than the residues and the two nonresidue points of every residue secant. Any weight-three direction belongs to X. For each p in X write x_p=1 if it is among the seventeen weight-three directions, and 0 otherwise. In every projective hyperplane h, let r(h) be its total residue weight. The established identity W(h)=24+3A(h) implies

    sum_{p in X, h(p)=0} x_p >= L(h)=max(0,ceil((24-r(h))/3)).

Also 0<=x_p<=1 and sum_p x_p=17. A finite exact certificate consists of positive integer D, nonnegative integer hyperplane coefficients y_h, and nonnegative integer point coefficients z_p, satisfying

    sum_{h:p in h} y_h <= D+z_p   (each p in X)
    sum_h L(h)y_h - sum_p z_p > 17D.

Indeed, multiply each lower bound by y_h, sum, interchange finite sums, then use the column upper bound and x_p<=1. This contradicts the displayed strict inequality. This is a purely integer verification, even if the candidate coefficients were discovered by a numerical solver.

For (graph4,2,7,8) and (kernel,9,7,8) the independent verify-extra.py verifies 906 point columns each. With D=10000, the exact respective lower numerators are 171116 and 171151. Both exceed 170000. Consequently the full weighted orbits of sizes 12 and 360 are excluded, in addition to the 1203 capacity exclusions. The 21 surviving assignments all represent one geometry.

The remaining graph4 index 3 has 897 eligible weight-three directions and eight residue-free hyperplanes; its simpler real covering relaxation has a minimum about 16.50088, not an obstruction. A binary feasibility attempt with all hyperplane bounds and all lines through a residue timed out without a completed certificate or candidate. A separate split host-incidence relaxation on the 171 weighted hyperplane orbits (stabilizer order eight) left each minimal hyperplane count feasible. These are exploratory runs and no exclusion is inferred from them.

## Exact replay receipt

verify-orbits.py exit 0:
```
graph orbits [((2, 7, 8), 12), ((3, 7, 8), 21)]
kernel orbits [((9, 7, 8), 360)]
EXACT WEIGHTED ISOMORPHISMS 393 representatives 3
```
verify-extra.py exit 0:
```
graph4 2 candidates 906 exact lower numerator 171116 denominator 10000 strict gap 1116
kernel 9 candidates 906 exact lower numerator 171151 denominator 10000 strict gap 1151
EXACT POINT COLUMNS 1812
NEWLY EXCLUDED 372 REMAINING 21 ONE WEIGHTED REPRESENTATIVE
```

SHA256:
- orbit-kernel.py 6f3c98b437703c02fa0c08d94d2b34a317d19731e0a485fc53642801297c3123
- orbit-graph.py 0d5a7619ebd056ef0ea4927f8f82ebdaf30efaa65b9cf98a09454d2f90800e5f
- verify-orbits.py 66414e882b6e2e901a029c27a680e5885007331a881c82567195f88cdb7624c0
- kernel-orbits.json dfe482a32fe84d36b4f7bfc082b5db404c1d55a1dd7ea91e64443313dee86602
- graph-orbits.json 1444a35a1fad45e4e80840804ed6ad9131a6de608b82c06e2bbb1af20f74494b
- verify-orbits.stdout 6a8a3586cac8531ff450f01e8d7229425ae3b894672570c6712a3fc597a62d93
- extra-cert.py ab53810c9b4939aad48247eb6452c494a43cd03cc1cc5216fb324019f4f1595d
- extra-certificates.json 095ae9e06153be9a78c8713e1eaf8d31682713b256a4dd30bb3fad68ba82b12b
- verify-extra.py 76494a2a26ea53f1bd8ddd762c5ce66bbc3add49674248d5121baf775413b58d
- verify-extra.stdout 4b36b5d50969365c45aef8f47013053c3c99af67aa9498bb132ff3651f119553
- last-weighted-orbit.json aca0fbcbc6b2bb7c06306baa29a58a74664c1376e3278ec94672e20eb19f0656

The full exact certificates and source inputs are saved in the local replay package. This is conditional mathematical progress and not a Lean acceptance, root submission, or merge. It changes no construction interval or other worker assignment.
