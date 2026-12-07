"""Verify the 134 literal six-blocks, their marked Steiner section and the 135 uncovered pairs."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
p=Path(__file__).resolve().parent
r=json.loads((p/'c13-arc-classes-46-1.packing.json').read_text())
B=r['blocks'];S=set(r['section']);A=set(r['arc']);V=set(range(66))
assert len(B)==134 and len(S)==13 and len(A)==27 and S<A<V
assert all(len(set(L))==len(L)==6 and set(L)<=V for L in B)
edges=Counter(e for L in B for e in combinations(sorted(L),2))
assert len(edges)==2010 and max(edges.values())==1
openpairs=[e for e in combinations(sorted(V),2) if e not in edges]
assert len(openpairs)==135 and all(not A.intersection(e) for e in openpairs)
section=[sorted(S.intersection(L)) for L in B if len(S.intersection(L))==3]
assert len(section)==26 and len({e for L in section for e in combinations(L,2)})==78
assert all(len(S.intersection(L)) in {0,1,3} and len(A.intersection(L)) in {0,3} for L in B)
assert sum(len(A.intersection(L))==3 for L in B)==117
print('66 labelled points, 134 six-blocks, 2,010 distinct pairs, 135 exterior pairs uncovered. The 26 triples of the marked 13-section cover all 78 section pairs exactly once.')
