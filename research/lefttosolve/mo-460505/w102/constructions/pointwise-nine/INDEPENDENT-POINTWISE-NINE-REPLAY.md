# Independent physical projective-line replay of the pointwise order-nine exclusion

This verifies the exact candidate enumeration in NO-POINTWISE-ORDER-NINE.md, f7b4874bfb8837172b59afaebc25f4b2fcf8946f. The algebraic normal forms and quadrangle normalization are shared prerequisites; the projective collinearity constraints and catalogue search are regenerated independently.

The C++ program builds all 99,463 projective lines in PG(6,3) by canonicalizing the sum and difference of two distinct normalized representatives and retaining the unique least pair of each line. It then records all 397,852 triples of distinct collinear directions. For each of the 31 normal-form and quadrangle representatives it constructs the actual nine physical orbit points for each exterior label and the four fixed projective points. It independently builds the entire forbidden singleton, pair and triple system by examining these physical collinear triples, propagating the four fixed vertices. It does not use the symbolic square-set conditions or the cross-chart correction formula of the primary Python enumeration. The direct generator confirms there is no incompatible pair across distinct charts and no forbidden triple using exactly two charts. It enumerates local subsets and normalizes the two largest charts, then searches the remaining chart pairs using bitsets. Every one of the 31 class counts and every one of the 1,134 complete four-mask tuples agrees exactly with the primary catalogue; agreement is on the sets of tuples, not only on counts. Thus every actual cap in the reduced domain is covered by the archived integer dual certificates.

Reproduce with:

    g++ -O3 -std=c++17 verify-pointwise-nine-physical.cpp -o physical-nine
    ./physical-nine > physical-nine.log
    python verify-pointwise-nine.py

Both exact verification commands exited zero. C++ last line:

    physical triples 397852 total 1134

The full C++ stdout SHA256 is e1b1fde5b6aa3dc771dd32ffe248244b083cfbd7cf5ab14992133be5e2251363. Its source commit is 05f408904c45d08af33c0019bc7c06c9e6c7affd, Git blob 41410b1e28268aa144ee653fd849ecade4f50cc3, SHA256 ac1c6788944992d1fd5381e694c7a33bbffd09781e54652790ad1b1405334692. GCC 14.2.0 (Debian 14.2.0-19). Remote source bytes match the executed local source. The standard-library Python verifier was run with Python 3.13.5 and checks all 1,134 exact certificates without an LP solver.

The catalogue comparison read the C++ output, converted the primary sorted four-tuples of label sets into four 27-bit integer masks, and asserted set equality for every class, including all empty classes. Output: 31 class counts and all 1134 complete four-mask tuples agree exactly.

Together with the separate elementary rank obstruction and independent 354,294-matrix replay at 2d93569ab015c6f9df75411886fc6d6fc924960e, this excludes every linear symmetry group of order nine or larger in the regular ternary translation family. The exact unrestricted MO 460505 statement remains open. No Lean-kernel verdict, upstream root submission, or merge is asserted.
