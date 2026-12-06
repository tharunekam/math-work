"""Check the minimized descending certificate without reproducing any search."""
import json
from itertools import combinations
from pathlib import Path

def odd_prime_factors(n):
    while n%2==0:n//=2
    p=3
    while p*p<=n:
        if n%p==0:
            yield p
            while n%p==0:n//=p
        p+=2
    if n>1:yield n

F=[0,1]
while F[-1]<2050:F.append(F[-1]+F[-2])
allowed={a+b*b for a in F[2:] for b in F[2:] if a%2 or b%2}
for key,g in json.loads(Path(__file__).with_name('descending-residue-trees.json').read_text()).items():
    count,parity=map(int,key.split('-'))
    atoms=[tuple(a) for a in g['atoms']]
    assert len(atoms)==len(set(atoms))
    rows=g['rows']
    assert len(rows)==len(g['bad'])
    for row,bad in zip(rows,g['bad']):
        assert len(set(row))==count and all(h in allowed and h%2!=parity for h in row)
        computed={(p,a%p) for a,b in combinations(row,2) for p in odd_prime_factors(abs(a-b))}
        assert computed=={atoms[i] for i in bad}
    states=g['states']
    for i,(assumed,row,children) in enumerate(states):
        a={atoms[j] for j in assumed}
        assert len({p for p,r in a})==len(a)
        assert all(0<=j<i for j in children)
        for atom in g['bad'][row]:
            p,r=atoms[atom]
            if any(q==p and r!=b for q,b in a):continue
            assert any({atoms[t] for t in states[j][0]}<=a|{(p,r)} for j in children),(i,atom)
    assert 0<=g['root']<len(states) and not states[g['root']][0]
    print('CHECKED',count,parity,len(rows),len(states),g['root'],flush=True)
