"""Replay both partial certificates against the immutable original target DIMACS."""
from pathlib import Path
import json
from collections import Counter

root=Path(__file__).resolve().parent
sub=root/'subtree'
clauses=[tuple(map(int,l.split()[:-1])) for l in (root.parent/'certificate/h4.cnf').read_text().splitlines()[1:]]
expected=json.loads((sub/'replay.json').read_text())['target_entailed_clause']
base_len=len(clauses)
nhints=0
for line in (sub/'lifted.lrat').read_text().splitlines():
    items=list(map(int,line.split()))
    rid=items.pop(0); j=items.index(0)
    assert rid==len(clauses)+1 and items[-1]==0
    c=tuple(items[:j]); reasons=items[j+1:-1]
    assert all(1<=r<rid for r in reasons)
    vals={-x for x in c}; assert not(vals&set(c))
    for index,r in enumerate(reasons):
        q=clauses[r-1]
        assert not (vals & set(q))
        unassigned=[x for x in q if -x not in vals]
        assert len(unassigned)<=1
        if not unassigned:
            assert index==len(reasons)-1
            break
        vals.add(unassigned[0])
    else: raise ValueError('hints do not reach conflict')
    nhints+=len(reasons); clauses.append(c)
assert list(clauses[-1])==expected
assert not any(set(c)<=set(expected) for c in clauses[:base_len])
certificate=json.loads((sub/'tree-original-variables.json').read_text())
assert sorted(certificate['cube'])==sorted(-x for x in expected)
nodes=iter(certificate['preorder'])
counts=Counter()
def bcp(cls, vals):
    while True:
        remaining=[]
        before=len(vals)
        for c in cls:
            if any(x in vals for x in c): continue
            rem=tuple(x for x in c if -x not in vals)
            if not rem: return None
            if len(rem)==1: vals.add(rem[0])
            else: remaining.append(rem)
        if len(vals)==before: return remaining
        cls=remaining
def verify(cls,vals):
    branch=next(nodes)
    rest=bcp(cls,vals)
    if branch==0:
        assert rest is None
        counts['conflicting_leaves']+=1
    else:
        assert rest is not None and branch not in vals and -branch not in vals
        counts['binary_nodes']+=1
        verify(rest,vals|{branch});verify(rest,vals|{-branch})
verify(clauses[:base_len],set(certificate['cube']))
assert list(nodes)==[]
out={'verified_target':'nonempty derived clause on the original H4 CNF','last_clause':expected,
     'rup_additions':len(clauses)-base_len,'positive_hints':nhints,
     'decision_tree_bytes':(sub/'tree-original-variables.json').stat().st_size,**counts}
print(json.dumps(out,indent=2))
