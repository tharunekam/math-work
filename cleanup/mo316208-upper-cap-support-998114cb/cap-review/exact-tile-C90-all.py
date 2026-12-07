"""Finite degree-only DFS for a bounded four-crossing branch at one width."""
from itertools import combinations
from collections import defaultdict,Counter
from fractions import Fraction
from pathlib import Path
import json,runpy
base=runpy.run_path(str(Path(__file__).with_name('exact-tile-C90-check.py')))
def quartets():
    slots=base['base_slots'](())
    groups=defaultdict(list)
    for k,a in slots:
        if k!=0 or a%2:continue
        for j,b in slots:
            if j==1 and b%2:groups[a+b].append((a,b))
    rows=[]
    for s,es in groups.items():
        es=sorted(es);w=[Fraction(1,b-a) for a,b in es];last={x:j for j,x in enumerate(w)}
        for i,j,k in combinations(range(len(es)),3):
            l=last.get(-w[i]-w[j]-w[k],-1)
            if l>k:rows.append(tuple(es[h] for h in (i,j,k,l)))
    return sorted(rows)
def compatible(q):
    es=[(90+8*j-a,90+8*j-b) for j in range(80) for a,b in base['Q']]+list(base['CORE'])+list(q)
    g=dict(es);assert len(g)==len(es)==len({b for a,b in es})
    seen=set()
    for start in g:
        v=start;path=set()
        while v in g and v not in seen:
            if v in path:return False
            path.add(v);v=g[v]
        seen.update(path)
    return True
def search(q,names,budget):
    ss=sorted(base['base_slots'](q))
    allrows=base['catalog'](names,set(ss));rows=sorted(allrows);idx={v:i for i,v in enumerate(ss)}
    masks=[sum(1<<idx[v] for v in allrows[r][1]) for r in rows]
    support=[sum(1<<j for j,r in enumerate(rows) if v in allrows[r][1]) for v in ss]
    block=[0]*len(rows)
    for j,r in enumerate(rows):
        for v in allrows[r][1]:block[j]|=support[idx[v]]
    nodes=0;chosen=[];cert=[]
    def dfs(todo,avail):
        nonlocal nodes
        if nodes>=budget:return 'budget'
        nodes+=1
        if not todo:return 'cover'
        best=None;field=None
        for k in range(len(ss)):
            if todo>>k&1:
                z=support[k]&avail
                if best is None or z.bit_count()<best.bit_count():best=z;field=k
                if not best:break
        options=[j for j in range(len(rows)) if best>>j&1]
        cert.append([ss[field],[rows[j] for j in options]])
        for j in options:
            chosen.append(j);result=dfs(todo^masks[j],avail&~block[j])
            if result!='contradiction':return result
            chosen.pop()
        return 'contradiction'
    status=dfs((1<<len(ss))-1,(1<<len(rows))-1)
    return dict(quartet=q,status=status,nodes=nodes,rows=len(rows),selected=[rows[j] for j in chosen] if status=='cover' else [],trace=cert)
if __name__=='__main__':
    allq=quartets();valid=[q for q in allq if compatible(q)];assert len(valid)==67
    cases=[search(q,'TGH',10000) for q in valid]
    q=tuple(sorted(base['QUARTET']))
    k=search(q,'TGHK',20000)
    result=dict(width=90,raw_neutral_quartets=len(allq),acyclic_compatible_quartets=len(valid),all_TGH_quartets=cases,
                TGH_status_counts=Counter(x['status'] for x in cases),TGH_total_nodes=sum(x['nodes'] for x in cases),
                fixed_S47_TGHK=k,scope='C90 original s0,z10 four forward odd arcs in one quartet; only named integer shapes',solver_calls=0)
    print(json.dumps(result,sort_keys=True,separators=(',',':')))
