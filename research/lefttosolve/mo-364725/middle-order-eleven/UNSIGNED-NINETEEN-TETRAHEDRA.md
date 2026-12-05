# All binary tetrahedral cycles on nineteen occupied facets

Up to permutation of vertices, precisely fifteen finite binary tetrahedral cycles of support size nineteen have no integral cycle with the same support and all coefficients of magnitude one. Fourteen of the exceptional types use eight vertices and one uses seven. There is no ground-size restriction. MINIMAL-CYCLE-FACET-BOUND.md at c06c558e6eb192664465a113929c55bec59f1a17 shows that an unsigned cycle of this weight must be minimal and then has at most nine vertices. Pad to nine for the calculation.

UnsignedTetra19.cpp at 73e773456e453d617a515cb6c7300b1d69743191 fixes an apex of maximum incidence, so the number g of tetrahedra avoiding it satisfies 9g≤95. Their binary boundary forces the other tetrahedra. The number of triangles in a binary tetrahedral boundary is even, so only odd g are relevant. Relabel one nonapex tetrahedron to the least four-mask. The finite loop enumerates all possible other nonapex tetrahedra with the same safe partial-boundary cutoff as the weight-fifteen/weight-seventeen search. Enumerating all orientations on these g tetrahedra (fixing the global sign) gives the exact signability test by integral coning. Every exception is emitted without a print limit to GroupOddTypes.cpp at e832d3ed6a6b8aba92633b08168f682207dd2721, which checks literal isomorphism on the facet families. The type multiplicities sum to the independent raw unsigned counter.

Compile each C++ source with g++ -std=c++20 -O3. Run the nineteen program with argument 19 and pipe stdout to GroupOddTypes, retaining the original program's stderr. Both processes exited zero; the raw grouped stdout has SHA-256 046f44f1bb5fd72f5f60a71e7f262531917d6bfabbb7755ea3943116127f3afa.

```text
terminal cone bases (including nonqualifying) 327161060
19 2873080 2725576
unsigned total 147504
```

Each line below gives the presentation multiplicity and all nineteen four-element masks of one type. Presentation multiplicities include equivalent labels and apex choices.

```text
2688 15 23 27 39 45 54 71 270 277 281 282 291 297 300 306 308 323 325 326
11232 15 23 27 39 45 54 78 263 277 281 282 291 297 300 306 308 326 330 332
11232 15 23 27 45 54 60 89 270 277 282 284 293 294 297 306 312 329 337 344
28800 15 23 27 39 45 54 89 263 270 277 282 291 297 300 306 308 329 337 344
14400 15 23 27 45 54 60 105 270 277 281 282 284 293 294 306 312 329 353 360
3552 15 23 27 39 45 71 78 277 278 281 282 291 294 297 300 323 325 330 332
5904 15 23 43 53 57 77 89 270 275 278 291 293 298 308 312 325 332 337 344
11808 15 23 27 45 54 101 102 270 277 281 282 297 300 306 308 325 326 353 354
11808 15 23 27 45 78 101 102 277 278 281 282 294 297 300 325 330 332 353 354
5904 15 23 27 45 85 105 113 270 278 281 282 293 300 305 325 329 340 360 368
8640 15 23 27 39 45 86 102 263 270 277 281 282 291 297 300 338 340 354 356
14976 15 23 43 51 77 86 92 270 277 284 297 298 305 306 325 326 329 338 344
4608 15 23 43 51 77 89 113 270 277 278 281 297 298 306 325 332 344 353 368
9216 15 23 27 45 86 101 116 270 277 281 282 297 300 308 325 326 338 353 368
2736 15 23 27 39 45 58 60 263 270 277 278 281 284 291 294 297 298 306 308
```

This result classifies the signed-support obstruction at weight nineteen for future apex-chart arguments. Separate work is needed to decide a particular old top-family completion from an unsigned support.
