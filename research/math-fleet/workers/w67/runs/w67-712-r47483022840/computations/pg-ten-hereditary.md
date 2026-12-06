# Ten-defect hereditary orbit roster (budget 15)

The input is the previously completed budget-15 six-subset screen, decompressed from pg-six-budget15.stdout.bz2 (archive SHA-256 88abed6e7a1411eae8e40d45cb8bbf0faf001326e0e74e0a976730c0e10fab41; decompressed SHA-256 b1835f5f4ede5a6b7f2d24a3096fc87dcd42864b9b490ca5ad7cd31d2b5e0ef4). Both were matched locally before execution. Every one of the 886 unknown six-orbits is retained, as are all 561 feasible ones.

As in the nine-defect filter, reinstating a missing PG triple can only remove residual old five-rows, so any feasible defect set at budget 15 has all its six-subsets in the allowed roster. For extension from size s−1 to s, choose an immediate subset and projectively map it to its recorded representative. Some single-element extension of that representative is therefore in the orbit of the candidate. Test all immediate subsets of the extension for membership in the preceding complete labelled roster. The condition is invariant under projectivities, so expanding every surviving orbit is complete. This is exactly the hereditary condition, not an old-row feasibility test. The program checks all 5,616 distinct induced permutations and all input orbit sizes and rejects intersecting output orbits. Combinatorial ranks index dense bitsets through size eight; absolute masks index hash sets thereafter.

Actual stdout summary:
```
size=6 reps=1447 labelled=6765252 feasible=561 unknown=886
size=7 reps=2323 labelled=11330124 attempts=66562 already=15649 rejected=48590
size=8 reps=2157 labelled=10498020 attempts=104535 already=15846 rejected=86532
size=9 reps=1111 labelled=5133544 attempts=94908 already=9009 rejected=84788
size=10 reps=317 labelled=1229098 attempts=47773 already=2627 rejected=44829
```

Compile g++ -O3 -std=c++17 ten-hereditary.cpp -o ten-hereditary, exit 0. Run ./ten-hereditary roster.txt > ten-hereditary.stdout, exit 0. The initial compile attempt failed because the assert macro needed parentheses around a template comma; no executable was produced by that attempt. The archived final source is the corrected executed source. Git source blob 8a7cf0798afd9ac9b4847b21a655ee5d9f31a1af, SHA-256 d957411daa57258ceb1e9db45ef02bc83abd24c9f53b6c660860413dae88b14c. Complete stdout 322 lines, blob 292f6bf82754c5b778504ef4ce7f92271aba7040, SHA-256 2cdcdc1b5a13f3197266d095aceb726259164148cd50968c39fc46e7401f335f. Lossless bzip2 archive blob f0d8984eb8edbb29387f1f072d2b65364a842885, SHA-256 ccc37799e6e73dfffe3ad9868936d184515e7762456c7ac55578e45b686d1f00.

The 317 surviving ten-orbits require old-row screening and residual-link exclusion. At least one has 130 old rows, so the 128-bit old-row solver must be widened before use. No kernel enumeration, unrestricted bound, exact limiting density or root is claimed.
