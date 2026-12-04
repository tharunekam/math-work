"""Replay Q menus, all pure upper maps, and the actual transfer with every upper slot exposed."""
from fractions import Fraction
from hashlib import sha256
from itertools import permutations
from pathlib import Path
import argparse
import json
import sys
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent))
from general_bulk import Period,high_slots,succ

def trace_q(t,c):
    E=[tuple(v)for v in c['edges']];assert sum(Fraction(1,a*a-b*b)for a,b in E)==0
    assert all(a>0 and b>0 and c['denominator']%(a*a-b*b)==0 for a,b in E)
    G=succ(E+[(t+8*j+a,t+8*j+b)for j in range(55)for a,b in Q])
    trunc=set(range(1,t+28))
    assert trunc-set(G)==set() and trunc-set(G.values())=={c['source']}
    entries=[c['source'],t+192+1,t+200+1,t+208+1]
    exits=[t+192,t+200,t+194,t+202]
    seen=set();w=[]
    for v in entries:
        while v not in exits:
            assert v in G and v not in seen;seen.add(v);v=G[v]
        w.append(exits.index(v))
    assert len(set(w))==4 and set(x for x,y in E)<=seen
    return w

def upper_front(C):
    ho,hi=high_slots(model,C)
    HHout=sorted(C-u for u in ho);HHin=sorted(C-u for u in hi)
    upp=[-192,-184,-190,-182];down=[-191,-183,-175]
    graph=succ([(8*j+a,8*j+b)for j in range(-60,1)for a,b in Q]);wire={}
    for key,start in [(('in',x),x)for x in HHin]+[(('up',i),x)for i,x in enumerate(upp)]:
        v=start;seen=set()
        while v not in HHout and v not in down:
            assert v in graph and v not in seen;seen.add(v);v=graph[v]
        wire[key]=('out',v) if v in HHout else ('down',down.index(v))
    return HHout,HHin,wire

def exposed(t,C,m,c,w,front):
    ho,hi,upper=front;off=t+8*m;n=off+C
    G=succ([tuple(e)for e in c['edges']]+[(t+8*j+a,t+8*j+b)for j in range(m+1)for a,b in Q])
    dom=set(range(1,n+1));starts=(dom-set(G.values()));ends=dom-set(G)
    assert starts=={c['source']}|{off+x for x in hi} and ends=={off+x for x in ho}
    covered=set()
    for v in starts:
        if v==c['source']:tag=('source',0)
        else:tag=('in',v-off)
        while v not in ends:
            assert v not in covered;covered.add(v);v=G[v]
        while True:
            kind,j=tag
            if kind=='out':assert v==off+j;break
            if kind in ('in','up'):tag=upper[tag]
            else:
                low=w[0 if kind=='source' else 1+(j+m)%3]
                tag=('up',2*(low//2)+(low%2-m)%2)
    assert covered==set(G)

def cover(w,upper):
    seen=set();v=0
    while v not in seen:seen.add(v);v=upper[w[v]]
    return len(seen)==4

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--build',action='store_true');args=parser.parse_args()
    data=json.loads((ROOT/'Q-menus.json').read_text())
    Q=tuple(map(tuple,data['packet']));model=Period(8,Q)
    assert model.lift()==data['lift'] and sorted(data['lift']['thresholds'])==sorted(set(data['lift']['thresholds']))
    assert min(data['lift']['thresholds'])==-2 and max(data['lift']['thresholds'])==65
    assert data['lift']['minimum_m']==2
    small={};total=0;transfers=0;maps=list(permutations(range(4)))
    worlds={C:upper_front(C)for C in (26,70,95)}
    for phase in data['results']:
        t=phase['t'];rec=phase['records'];cov=[]
        for c in rec:
            w=trace_q(t,c);assert [phase['exit'].index(c['wiring'][e])for e in phase['entry']]==w
            cov.append({i for i,u in enumerate(maps)if cover(w,u)})
            for C,front in worlds.items():
                for m in range(2,8):exposed(t,C,m,c,w,front);transfers+=1
        remaining=set(range(24));kept=[]
        while remaining:
            i=max(range(len(rec)),key=lambda k:len(remaining&cov[k]));assert remaining&cov[i]
            kept.append(rec[i]);remaining-=cov[i]
        small[str(t)]=kept;total+=len(rec)
    result=dict(packet=Q,entries=data['results'][0]['entry'],exits=data['results'][0]['exit'],phases=small,
                verified_forests=total,abstract_upper_maps=24,covered_phase_upper_pairs=192,finite_transfer_checks=transfers,
                Q_menu_sha256=sha256((ROOT/'Q-menus.json').read_bytes()).hexdigest())
    compact=json.dumps(result,separators=(',',':'))+'\n';file=ROOT/'Q-universal.json'
    if args.build:file.write_text(compact)
    assert compact==file.read_text()
    print('forests',total,'compact',sum(map(len,small.values())),'upper maps',8*24,'actual finite transfers',transfers,
          'sha256',sha256(file.read_bytes()).hexdigest())
