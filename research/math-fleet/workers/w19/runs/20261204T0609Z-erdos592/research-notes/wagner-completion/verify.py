"""Check the saved finite refutation directly using only Python's standard library."""
from itertools import combinations
from pathlib import Path
import json

def verify(source):
    data=json.loads(source.read_text())
    pairs=list(combinations(range(17),2))
    idx={p:i+1 for i,p in enumerate(pairs)}
    rules=data['rules']
    a,b=0,1
    cycles=[[a,b,12+i,2+i,7+i] for i in range(5)]+[list(range(2,7))]
    ordered=lambda u,v:tuple(sorted((u,v)))
    base={ordered(t[i],t[(i+1)%5]) for t in cycles for i in range(5)}
    for clause,(kind,shape) in rules:
        if kind=='edge':
            e=tuple(shape)
            assert e in base and clause==[idx[e]]
        elif kind=='tri':
            assert len(set(shape))==3
            assert set(clause)=={-idx[p] for p in combinations(sorted(shape),2)}
        else:
            assert kind=='cycle'
            vertices,edge_list=shape
            assert len(vertices)==len(set(vertices))==6
            edges=set(map(tuple,edge_list))
            assert len(edges)==6
            assert all(sum(i in p for p in edges)==2 for i in vertices)
            reached={vertices[0]}
            for _ in range(6):
                reached.update(v for p in edges if reached.intersection(p) for v in p)
            assert reached==set(vertices)
            assert set(clause)=={(-1 if p in edges else 1)*idx[p] for p in combinations(sorted(vertices),2)}
    def branch(t,known):
        known=set(known)
        for fact,number in t['steps']:
            clause=rules[number][0]
            assert abs(fact) not in {abs(p) for p in known}
            assert fact in clause and all(-p in known for p in clause if p!=fact)
            known.add(fact)
        if 'end' in t:
            assert all(-p in known for p in rules[t['end']][0])
            return 1
        pivot=t['pivot']
        assert pivot>0 and pivot not in known and -pivot not in known
        return branch(t['yes'],known|{pivot})+branch(t['no'],known|{-pivot})
    return {'rule_counts':{k:sum(r[1][0]==k for r in rules) for k in ('edge','tri','cycle')},
            'contradictory_branches':branch(data['unit_resolution'],set())}
if __name__=='__main__':
    print(json.dumps(verify(Path(__file__).with_name('resolution.json')),sort_keys=True))
