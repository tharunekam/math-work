"""Replay old/new lower cap data using an explicit finite graph with eleven cut vertices."""
from fractions import Fraction
from hashlib import sha256
from itertools import permutations
from pathlib import Path
import argparse
import json

HERE = Path(__file__).resolve().parent
PACKET = ((5,9),(10,4),(17,-3),(22,-8),(8,2),(-1,11),(-4,14),(-13,23))
SMALL_IN = (8,10,12,14)
SMALL_OUT = (2,4,6)


def check_packet():
    for midpoint in {a+b for a,b in PACKET}:
        assert sum((Fraction(1,a-b) for a,b in PACKET if a+b==midpoint),Fraction()) == 0
    assert len({a%8 for a,b in PACKET}) == len({b%8 for a,b in PACKET}) == 8


def verify(t, denominator, edges, sources, sinks):
    assert all(x>0 and y>0 and x!=y and denominator % (x*x-y*y)==0 for x,y in edges)
    assert sum((Fraction(1,x*x-y*y) for x,y in edges),Fraction()) == 0
    assert len(edges)==len({x for x,y in edges})==len({y for x,y in edges})
    # The eleven distinguished cut vertices for the three tours are all inside
    # this explicit graph. Increasing a cut by 48 keeps every canonical label.
    bulk=[(t+8*j+a,t+8*j+b) for j in range(40) for a,b in PACKET]
    cut=t+144
    bottom=set(range(1,t+24))
    assert bottom-{a for a,b in bulk}=={a for a,b in edges}|set(sinks)
    assert bottom-{b for a,b in bulk}=={b for a,b in edges}|set(sources)
    assert set(sources).isdisjoint(b for a,b in edges)
    assert set(sinks).isdisjoint(a for a,b in edges)
    graph=dict(bulk+edges)
    assert len(graph)==len(bulk)+len(edges)==len(set(graph.values()))
    assert min((*graph,*graph.values()))>=1
    entries=[*sources,cut,cut+8,cut+16,cut+1,cut+9]
    exits=[*sinks,*(cut+3+8*j for j in range(6))]
    covered=set()
    wiring=[]
    for start in entries:
        v=start
        while v not in exits:
            assert v not in covered and v in graph
            covered.add(v)
            v=graph[v]
        wiring.append(exits.index(v))
    assert set(wiring)==set(range(len(exits)))
    assert covered.issuperset(x for x,y in edges)
    return wiring


def check_old():
    raw=(HERE.parent/'lowcap/certificates.json').read_bytes()
    assert sha256(raw).hexdigest()=='ae7b6e1b8d07c87e1acecc81a28fb8961a40846c41d0d8c9bcdcf12bcddcd5a3'
    obj=json.loads(raw);perms=list(permutations(range(6)));total=0
    for t in range(14,22):
        phase=obj[str(t)]
        for cap in [phase['sample'],*phase['menu']]:
            wire=verify(t,cap['denominator'],[tuple(e) for e in cap['arcs']],[cap['source']],[])
            assert wire==cap['wiring']
        for hi in perms:
            assert any(full_cycle([hi[k] for k in cap['wiring']]) for cap in phase['menu'])
        total+=len(phase['menu'])
    return total


def full_cycle(perm):
    seen=set();i=0
    while i not in seen:
        seen.add(i);i=perm[i]
    return len(seen)==len(perm)


def build():
    obj={}
    for t in range(30,38):
        records=[];seen=set()
        for line in (HERE/f'run-{t}.txt').read_text().splitlines():
            p,d,*arcs=line.split()
            assert int(p)==t
            edges=[tuple(map(int,s.split(','))) for s in arcs]
            wiring=verify(t,int(d),edges,SMALL_IN,SMALL_OUT)
            assert tuple(wiring) not in seen
            seen.add(tuple(wiring))
            records.append(dict(denominator=int(d),edges=edges,wiring=wiring))
        assert records
        obj[t]=records
    return json.dumps(obj,separators=(',',':'))+'\n'


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--build',action='store_true');a=p.parse_args()
    check_packet()
    print('Old six-port menus verified independently:',check_old())
    path=HERE/'certificates.json'
    if a.build:path.write_text(build())
    raw=path.read_bytes();obj=json.loads(raw)
    assert set(obj)==set(map(str,range(30,38)))
    for t,records in obj.items():
        for row in records:
            assert verify(int(t),row['denominator'],[tuple(e) for e in row['edges']],SMALL_IN,SMALL_OUT)==row['wiring']
        assert len(records)==len({tuple(row['wiring']) for row in records})
    print('New nine-port menus verified independently:',{t:len(recs) for t,recs in obj.items()})
    print('SHA-256:',sha256(raw).hexdigest())
