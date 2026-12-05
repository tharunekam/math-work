from pathlib import Path
import itertools,re,json
p=Path(__file__).resolve().parent
import hashlib
raw = (p / 'published.des').read_bytes()
assert hashlib.sha256(raw).hexdigest() == 'b6650e1604d2efeb0680138a2fd7e041f4ac0b83ec577e2b1a4e7da0639cce16'
text = raw.decode()
tables = []
for part in text.split('blocks :=')[1:]:
    rows = [tuple(map(int, re.findall(r'\d+', row))) for row in
            re.findall(r'\[\s*\d+(?:,\s*\d+){5}\s*\]', part.split('isBinary')[0])]
    assert len(rows) == 143 and all(len(set(row)) == 6 for row in rows)
    pairs = [tuple(sorted(pair)) for row in rows for pair in itertools.combinations(row, 2)]
    assert len(set(pairs)) == len(pairs) == 2145
    assert {x for row in rows for x in row} == set(range(1, 67))
    tables.extend(rows)
assert len(tables) == 429
(p / 'known-designs.txt').write_text(''.join(' '.join(map(str, row)) + '\n' for row in tables))
with (p/'pair-orbits.txt').open('w') as f:
 for d,part in enumerate(text.split('autGroup := Group(')[1:]):
  generators=[]
  for entry in re.split(r'(?<=\))\s*,\s*(?=\()',part.split(']')[0]):
   g=list(range(67))
   for c in re.findall(r'\(([\s\d,]+)\)',entry):
    v=[int(n) for n in c.split(',')]
    for x,y in zip(v,v[1:]+v[:1]):g[x]=y
   generators.append(tuple(g))
  group={tuple(range(67))}; todo=list(group)
  while todo:
   g=todo.pop()
   for h in generators:
    s=tuple(g[h[i]] for i in range(67))
    if s not in group:group.add(s);todo.append(s)
  assert len(group)==39
  blocks={tuple(sorted(r)) for r in tables[d*143:(d+1)*143]}
  assert all({tuple(sorted(g[x] for x in row)) for row in blocks}==blocks for g in group)
  pairs=list(itertools.combinations(range(1,67),2)); rr={min(tuple(sorted((g[x],g[y]))) for g in group) for x,y in pairs}
  print(d+1,len(rr));(p/f'group{d+1}.json').write_text(json.dumps(sorted(group)))
  for x,y in sorted(rr):print(d,x-1,y-1,file=f)
