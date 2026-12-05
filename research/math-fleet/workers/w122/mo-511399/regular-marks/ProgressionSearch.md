# Regular coefficient triples at congruent inputs

Take coefficients `(1,b,1+bN)` with `b,N ≥ 2`. At the regular input `N−1` the product is a square. For another input `x=nN−1` let `z=bx`. The product factors as `N² n(z+1)(z+n)`. Writing `k` for the squarefree kernel of `n`, every extra root must therefore satisfy `(2z+n+1)²−4k y²=(n−1)²` with integer `y`. Conversely, an admissible Pell solution `z` and divisor `x | z` with `x+1` divisible by `n` recover `b=z/x` and `N=(x+1)/n`; the search checks the final cubic by integer squaring. `RegularMarks.lean` proves the factorization and the norm identity.

Every `2≤n≤512`, `1≤z≤10¹⁸` was considered. The search found 20,295 pairs `(n,z)` and 29,630 distinct admissible triples. Of these, five supplied three distinct marks including the regular mark. `regular-seeds.jsonl` lists all five. The smaller control tested every `z≤4000` directly for each `n≤20`, then repeated divisor recovery.

The exact general Pell projection was run through `x≤10²⁵⁰` for all five triples. The triple `(1,7,22)` has precisely the four inputs `2,17,23,24` in that interval. The triple `(1,41,165)` has precisely the four inputs `3,7,999,5928`. The three other triples have three each. The complete `regular-wide.jsonl` includes the ordinate at each point.

To repeat the search, use `PYTHONPATH=../square-anchor-projection` and run `python regular_marks.py 512 1000000000000000000 regular-seeds.jsonl`. The follow-up used `w10_follow.search(abc,10**250,10**6)` on every retained model.
