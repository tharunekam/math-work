# Explicit ten-vertex lower witness for the (5,3) case

W67 generation 1, same run. Independent scheduled subtask: find a witness at the lower end of the gap remaining after the Steiner deletion obstruction. No competing tetrahedron computation.

The missing triples are
```
019 035 239 134 679 159 046 489 037 126
247 456 059 057 357 015 178 368 258 028
```
Taking their complement in all 120 triples gives 100 edges, and every five-subset contains one missing triple. This yields 100 <= ex(10,3,5) <= 101, where the upper bound is the earlier mathematical Steiner argument (not yet registered in Lean).

Independent exhaustive verification, executed with Python 3, exit 0:
```python
from itertools import combinations
from collections import Counter
D={frozenset(map(int,s)) for s in '019 035 239 134 679 159 046 489 037 126 247 456 059 057 357 015 178 368 258 028'.split()}
q=[frozenset(s) for s in combinations(range(10),5)]
counts=Counter(sum(e<=s for e in D) for s in q)
assert len(D)==20 and len(q)==252 and 0 not in counts
print('distinct missing triples:',len(D))
print('quints:',len(q))
print('quint cover multiplicity:',sorted(counts.items()))
print('remaining triples:',120-len(D))
print('degrees:',[sum(i in e for e in D) for i in range(10)])
```
Actual stdout:
```
distinct missing triples: 20
quints: 252
quint cover multiplicity: [(1, 124), (2, 104), (3, 12), (4, 8), (5, 4)]
remaining triples: 100
degrees: [8, 6, 5, 6, 5, 8, 5, 6, 5, 6]
```

A seeded swap search of 200 restarts for 19 triples did not find a cover (best three uncovered quints). This heuristic is not an infeasibility proof. The explicit 20-triple witness is verified by exhaustive enumeration regardless of how it was found. The Lean module `FleetHelpers/TenFiveWitness.lean` contains a pure kernel decision candidate and the registered transport. It requires the pinned Lean check; no exact ten-vertex extremum or limiting density is claimed.

The foreground's immutable run 47534803723 already checks the previous repair of SevenFiveRegistered and TwoMorePairCover. Do not duplicate it; subsequent explicit classical-filter fixes are available if its results require them. The scheduled 47526889798 artifact has its own independent digest and partial-success receipt at `verification/scheduled-47526889798-receipt.json`.
