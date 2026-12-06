# Six missing PG triples: complete native exclusion at size 69

The previous packing screen (e0990b8cf8f601d2e04b93bffea8b4e388c65470) leaves precisely four orbits in which the old five-sets can be covered by at most twelve noncollinear triples. Enumerate the raw actual extra triples on each remaining orbit. Branching on an uncovered old five-set includes all triples of any feasible completion which hit that row. The relaxed mask oracle prunes only if it returns 0; it does not restrict which raw triples can be chosen. No chosen triple can recur on the branch because it has no uncovered rows left. Thus any putative cover has a terminal prefix. Every terminal path actually has length twelve, hence saturates the extra budget. There are 2131 paths (not necessarily distinct unordered families).

For each terminal prefix of length n, search for n−6 pairs which hit each of its triples. Such a compression, extended by one chosen pair per unused extra, would give a cap transversal of at most 17 pairs including the link at the new vertex: e+p≤23, less six saved pairs. This contradicts the prior native cap-transversal minimum 18. There are 1845 compressed paths. The remaining 286 paths are tested directly: form every old four-set lacking a retained PG triple or a prefix triple, and ask whether at most 23−n pairs hit them. Even without saturation the replacement lemma in pg-defect-six-screen.md shows this is necessary. Here n=12 in every case. The exact search tries all pair choices in the first uncovered row, quotienting only equal or dominated residual masks. The top-gain and disjoint-support packing bounds apply as in the old-row screen. The cache records only fully excluded residual states and budgets. No resource cutoff is used in the residual link search. All 4702 link-search nodes together give zero feasible links.

Together with the preceding defect zero-through-five exclusions, this proves at the native level: every fourteen-point five-cover retaining at least 46 of the 52 PG(2,3) triples has at least 70 triples, conditional on the already recorded cap-incidence and cap-transversal facts. It does not establish an unrestricted extremal upper bound or any exact limiting density. Finite Lean registration remains outstanding.

## Reproduction and receipt

First reproduce w67_pg_six_packing_final.cpp as in pg-defect-six-packing.md. Then:
```sh
python - <<'PY'
from pathlib import Path
s=Path('w67_pg_six_packing_final.cpp').read_text(); s=s[:s.index('int main()')].replace('limit=1000000','limit=1000000000'); Path('w67_pg_six_prefix.cpp').write_text(s+Path('w67_pg_six_prefix_tail.cpp').read_text())
PY
g++ -std=c++17 -O3 w67_pg_six_prefix.cpp -o w67_pg_six_prefix
./w67_pg_six_prefix > w67_pg_six_prefix.stdout
```

Compiler g++ (Debian 14.2.0-19) 14.2.0. Compile and execution exit 0. Tail SHA-256 67510220fd08ebf89aeb8a06cb251ac0e02616b804f7ec0eb2a6b78f34f6947c, Git blob 7266c65bf41fc666410d1e17002061204e93e410. Generated source SHA-256 eeb65c19604e966fee0d1631e2b4ba62d752983ec842ddff63cde403744021e7, Git blob 1ef7abfb5d1b5156e3547cf1ec019f4c561173f9. Full actual stdout SHA-256 a20533c90aada8fa6913b26d19f35000efe5672cc50c5e85c449dd32ced8ae2a, Git blob 81192f516aa6f281926ab7e2d90177da81e5ffaf, 459 bytes. The old-row oracle did not hit the raised cutoff: each orbit had fewer than 91,000 calls. All counts are from the committed stdout.
