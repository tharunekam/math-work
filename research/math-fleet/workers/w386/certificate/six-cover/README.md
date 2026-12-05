# Six ordered views of one point set

`SixCover.lean` connects the six explicit views to the fifteen-point definitions in `W386Planar`. The seed has integer coordinates in a 204 by 53 rectangle. Multiplying by each of six integer similarity matrices and sorting by the first coordinate yields the six lists. The functions `seedX`, `seedY`, `matrixA` through `matrixD`, `reindex`, `X` and `Y` specify the construction.

The theorem `W386SixCover.six_cover` assigns a view to each of the three patterns and sixteen labelled deletions. The theorem `W386SixCover.view_properties` gives increasing first coordinates, general position, the packet property, a negative five-cap and exclusion of all four finite outcomes for each view. For every increasing six-subset it also supplies a point with positive barycentric weights in a triangle of three other points. The theorems `seed_transform`, `reindex_inverse` and `similarity` check the matrix formulas, the inverse permutations and the similarity equations.

The lower bound `W386Planar.five_cannot_cover` applies to arbitrary triple colorings. The theorem `W386SixCover.hasCover_iff` in `SixMinimum.lean` combines this bound with the six integer views and proves the exact criterion for every natural family size, including zero.

For a complete build from source, run `python ../planar/verify.py /path/to/lean --six`. The combined fresh import checks the minimum theorem together with its upper bound, lower bound and geometric conclusions.

With the checked planar dependencies beside this directory, run `python generate.py` to regenerate the source tables and `python verify.py /path/to/lean` to check the new modules in a clean temporary directory. The source coordinates are `../planar/six-lists.json`, SHA-256 `c8058bd660642b37af55814dc715e2ec24e98fcfc754900a601f0e978bec0cea`. The runner requires Lean 4.33.1 at commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. It records the reused dependency sources and object digests, the new sources, native timings and a fresh-import axiom report in `verified.json`.
