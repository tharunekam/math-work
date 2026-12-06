# Six missing PG triples: bounded native screening and exact residual-link reduction

Suppose a fourteen-point five-cover has at most 69 triples and exactly 46 of the 52 PG triples on thirteen old points. Let E be its other old triples, P the link at the new point, and e,p their sizes. Then e+p≤23. The earlier PG incidence counts give 234≤4e+18p, hence 14e≤180 and e≤12.

The executed C++ screening source enumerates all six-subsets of the 52 PG triples. It uses combinadic ranks (sum of binomial(a_i,i+1) for the sorted zero-indexed entries) to mark labelled configurations. Each projectivity is checked to be a permutation preserving the PG triples, and the explicitly generated images of each representative are checked to be disjoint from all earlier classes. Their sizes sum to binomial(52,6)=20,358,520. In each class the old five-set rows with no retained PG triple must be covered by at most 12 noncollinear triples. The 128-bit row masks are sufficient: the largest row roster has 70 rows. Deleting zero or dominated masks preserves existence of a cover, and a branch on every mask hitting a selected uncovered row is exhaustive. The maximum remaining coverage gain times the remaining budget is a valid upper bound; failed states are memoized only after exhaustive failure. The 2,000-node cutoff propagates UNKNOWN rather than impossibility.

The completed screen proves that 833 classes (3,738,358 labelled six-defect patterns) cannot arise in such a cover. 3,345 classes (16,620,162 labelled patterns) hit the cutoff; NONE of those are claimed impossible or feasible. This is a strict partial classification, conditional on the PG cap-incidence facts, not a global extremal bound.

## Residual-link replacement removes the saturation requirement

Let R be the old four-sets containing no retained PG triple, and let T⊆E cover every old five-set missed by the retained PG triples. For each e∈E\\T choose a pair pick(e)⊆e. Define Q=P∪{pick(e):e∈E\\T}. If a row q∈R contains no member of T, then its five-set after adjoining the new point must be hit by P or by E\\T. In either event q contains a pair from Q. Furthermore |Q|+|T|≤p+e. Thus every small cover can be replaced, without increasing size or altering the retained PG triples, by one using only the old prefix T and a link of at most 23−|T| pairs. Conversely any such T and Q with those row-cover properties produces a five-cover. In particular the direct residual-link search is valid for terminal prefixes of ANY size ≤12, not merely saturated prefixes of size 12. This also eliminates the need to enumerate arbitrary old-extra supersets of a terminal prefix.

For a general defect count d, the same argument gives |Q|+|T|≤17+d for total ≤69. To exclude all six-defect classes it remains to finish the old-row search for the UNKNOWN roster, then enumerate raw terminal prefixes and exclude the residual links (or find a counterexample). No claimed result depends on a cutoff being a contradiction.

## Actual run

Source: computations/w67_pg_six_screen.cpp at f03852bf5168265ebcae563487e1f5d2d14c56a9; Git blob 7d1a045f187f0e752cd778117aac995aa6726bac (read back byte-identical to executed source). SHA-256 890a0b7b8431c7761f680160ac6380f4ae503b93d9b7da13191233d4089e0d20.

Compiler: g++ (Debian 14.2.0-19) 14.2.0. Commands: g++ -std=c++17 -O3 w67_pg_six_screen.cpp -o w67_pg_six_screen; ./w67_pg_six_screen > w67_pg_six_screen.stdout. Exit 0. Actual final stdout line:

```
group=5616 missing=20358520 reps=4178 excluded=833 feasible=0 cutoff=3345 excluded_labelled=3738358 feasible_labelled=0 cutoff_labelled=16620162 nodes=7450662 maxRows=70
```

Full stdout is 190206 bytes, 3346 lines, SHA-256 f5d2a7833ea25c880f6bf79db5f30c69f94960590fa4c69237241fd09805f630, Git blob hash cdd3e0826f5d9a3c7677d6157cba302b3b043f29. Only the actual final line and digest are archived here; the full unresolved roster can be reproduced by executing the exact source. A preceding 100,000-node-per-class attempt exceeded the execution timeout and did not finish; no completed result or exit code is claimed for that attempt. Its source differs only in the limit, SHA-256 f4ec991f4d8b8e7d2171239aeb6ec88964eafa3e42cecfef9c04c6772f31c431; partial stdout SHA-256 60242b32feba123fdbdf21447aecf9a0dbec70645a94172148cbf0905ec38f56.

No kernel registration of the six-defect enumeration is claimed. This does not determine a limiting density or prove the root.
