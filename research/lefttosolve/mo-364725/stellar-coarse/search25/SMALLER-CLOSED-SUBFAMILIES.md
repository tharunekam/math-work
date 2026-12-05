# Smaller closed subfamilies at the 25-tetrahedron cap

For primitive injective physical tetrahedron boundaries with 25 columns there is no hidden case above an earlier closed carrier in the first-closure search. The 23- and 24-cell catalogues are complete on every ground. In fact any closed binary-independent 25-family containing a proper nonempty closed subfamily has a nonzero mod-three dependency.

A proper closed subfamily has size 23 or 24, since through size 22 all independent tetrahedral families peel. For a 23-core F₀, the two further tetrahedra T,U share at most one triangle. Every new triangle must occur in both to maintain closure. If there is no such triangle, ∂T is a binary 2-cycle of F₀; if there is one, ∂(T+U) is such a cycle. Every catalogued 23-core has H₂(F₀;F₂)=0. Thus in either case the new top columns are dependent together with the old, contrary to hypothesis.

For a proper 24-core F₀, every triangle of the added tetrahedron must already belong to F₀. Then ∂T must represent a nonzero class in H₂(F₀;F₂), again by column independence. Computing that group directly from the literal boundary matrices of all 47 records in the adjacent cores24.jsonl gives dimension zero on 46 of them and one only on zero-based record 43. Its 24 tetrahedra are:

```
15 23 27 45 46 85 86 99 101 106 114 153 154 163 166 169 178 195 198 202 209 228 232 240
```

The only actual extra tetrahedron masks whose four triangles are already present and whose column increases binary rank are 39,43,71,83,139,147. The old record already supplies a nonzero ternary kernel vector (its ternary rank is 23). Extend it by a final zero. It witnesses a nonzero ternary dependency for every such 25-column extension, regardless of how the added tetrahedron meets the old cycle.

Reproduce with Python from the search25 directory, using the parent catalogue. The checks use integer parity Gaussian elimination; no Smith normal form assumptions enter.

```python
import json
from pathlib import Path

def boundary(m):
    return [m ^ (1 << i) for i in range(m.bit_length()) if m >> i & 1]

def rank(faces):
    pivots = {}
    for face in faces:
        x = sum(1 << row for row in boundary(face))
        while x:
            p = x & -x
            if p not in pivots:
                pivots[p] = x
                break
            x ^= pivots[p]
    return len(pivots)

records = [json.loads(line) for line in Path("../cores24.jsonl").read_text().splitlines()]
positive = []
for index, record in enumerate(records):
    old = record["top_simplices"]
    triangles = {r for t in old for r in boundary(t)}
    assert rank(old) == 24
    b2 = len(triangles) - rank(triangles) - 24
    if not b2:
        continue
    assert b2 == 1
    extras = [t for t in range(1 << max(old).bit_length())
              if t.bit_count() == 4 and t not in old
              and set(boundary(t)) <= triangles and rank(old + [t]) == 25]
    positive.append((index, extras))
    z = record["nullvector"]
    assert any(i % 3 for i in z)
    for r in triangles:
        assert sum(q * (-1)**((r & ((t^r)-1)).bit_count())
                   for t,q in zip(old,z) if r & t == r) % 3 == 0
assert positive == [(43, [39,43,71,83,139,147])]
```

The archived search25 receipts also now cover every one of the sixteen partitions of the specified eight-triangle minimum link at a30b8ee3ad90bc2ee84c549b88b0a152a69a7ca3. Together they made 479,015,263 visits and 7,730,837 dependency prunes with no terminal on that link. Other minimum-link classes must still be exhausted before a full size-25 primitive census can be claimed.
