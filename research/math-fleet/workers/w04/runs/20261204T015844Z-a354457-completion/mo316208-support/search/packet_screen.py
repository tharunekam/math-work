"""Check translated packet choices before solving their residual HH arc system."""
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import argparse,json
from direct_cap import prepare,restrict_group
from three_bridge import PACKET,pole_table


def packet(t):return [(t-a,t-b) for a,b in PACKET]


def residual(centers):
    return freeze([e for t in centers for e in packet(t)])


def freeze(es):
    _,fixed,bulk,O,I=prepare()
    parents={}
    def root(x):
        if x not in parents:parents[x]=x
        if parents[x]!=x:parents[x]=root(parents[x])
        return parents[x]
    for a,b in es:
        if a not in O or b not in I:return
        u,v=root(O.pop(a)),root(I.pop(b))
        if u==v:return
        parents[u]=v
    assert not pole_table(es)
    return es,{a:root(c) for a,c in O.items()},{b:root(c)for b,c in I.items()}


def screen(centers):
    residual_data=residual(centers)
    if not residual_data:return
    es,O,I=residual_data
    grouped=defaultdict(list)
    for a in O:
        for b in I:
            if a!=b and O[a]!=I[b]:grouped[a+b].append((a,b))
    choices=[]
    for raw in grouped.values():
        ws,_=restrict_group(raw);choices.extend(ws)
    adj=defaultdict(list)
    for a,b in choices:adj[a].append(b)
    matched={}
    def insert(a,seen):
        for b in adj[a]:
            if b in seen:continue
            seen.add(b)
            if b not in matched or insert(matched[b],seen):
                matched[b]=a;return True
        return False
    for a in O:insert(a,set())
    return {'centers':centers,'fixed_arcs':len(es),'residual_port_count':len(O),'matching':len(matched),'arcs':len(choices),'isolated_out':sorted(set(O)-{a for a,b in choices}),'isolated_in':sorted(set(I)-{b for a,b in choices})}


if __name__=='__main__':
    P=argparse.ArgumentParser(description=__doc__);P.add_argument('--output',required=True,type=Path);P.add_argument('--min',default=4,type=int);P.add_argument('--all',action='store_true');args=P.parse_args()
    eligible={t for t in range(190) if residual([t])}
    reports=[]
    for size in range(9,args.min-1,-1):
        viable=0;total=0
        for phase in range(8):
            entries=sorted(t for t in eligible if t%8==phase)
            groups=combinations(entries,size) if args.all else [entries[i:i+size] for i in range(len(entries)-size+1)]
            for group in groups:
                result=screen(group)
                if not result:continue
                total+=1
                if result['matching']+1>=result['residual_port_count']:
                    viable+=1;reports.append(result)
        print(size,total,viable,flush=True)
        args.output.write_text(json.dumps(reports,indent=2)+'\n')
