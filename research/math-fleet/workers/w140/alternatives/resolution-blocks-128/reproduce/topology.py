"""Reorder independent LRAT rows inside fixed windows and measure shared antecedents."""
import argparse
from collections import Counter
import gzip
from hashlib import sha256
import json
from pathlib import Path

ORIGINALS = 35751

def load(trace):
    rows=[]
    for raw in gzip.decompress(trace.read_bytes()).splitlines():
        values=list(map(int,raw.split()))
        cut=values.index(0,1)
        rows.append((values[0],tuple(values[1:cut]),tuple(values[cut+1:-1])))
    return rows

def ordered(rows, window, mode):
    order=[]
    for start in range(0,len(rows),window):
        section=rows[start:start+window]
        pos={j:k for k,(j,c,p) in enumerate(section)}
        children=[[] for _ in section]
        needs=[0]*len(section)
        parents=[set(p) for j,c,p in section]
        for k,ps in enumerate(parents):
            for p in ps:
                if p in pos:
                    needs[k]+=1
                    children[pos[p]].append(k)
        ready={k for k,n in enumerate(needs) if n==0}
        frontier=set()
        for i in range(len(section)):
            if not ready:raise ValueError('cycle in conventional input')
            if i%8 == 0:
                frontier.clear()
                chosen=min(ready)
            else:
                def rank(k):
                    overlap=len(frontier&parents[k])
                    count=len(parents[k])
                    if mode=='count':return overlap,-k
                    if mode=='fraction':return overlap/max(1,count),overlap,-k
                    if mode=='mixed':return 4*overlap+20*overlap/max(1,count),-k
                    if mode=='distance':return (overlap*14-k/80),-k
                    raise ValueError('unknown scoring rule')
                chosen=max(ready,key=rank)
            ready.remove(chosen)
            order.append(start+chosen)
            frontier.update(parents[chosen])
            for child in children[chosen]:
                needs[child]-=1
                if not needs[child]:ready.add(child)
    return order

def stats(rows,order):
    return sum(len(set().union(*(rows[i][2] for i in order[k:k+8]))) for k in range(0,len(order),8))

def save(rows,order,out):
    new={}
    raw=bytearray()
    for k,i in enumerate(order):
        old,clause,parents=rows[i]
        id=ORIGINALS+1+k
        ps=[p if p<=ORIGINALS else new[p] for p in parents]
        raw.extend((' '.join(map(str,[id,*clause,0,*ps,0]))+'\n').encode())
        new[old]=id
    if rows[order[-1]][1]:raise ValueError('last clause not empty')
    out.write_bytes(gzip.compress(raw,mtime=0))
    return sha256(raw).hexdigest()

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('trace',type=Path);p.add_argument('--window',type=int);p.add_argument('--mode',default='count');p.add_argument('--output',type=Path)
    a=p.parse_args();rows=load(a.trace)
    if a.window:
        order=ordered(rows,a.window,a.mode);print(json.dumps(dict(window=a.window,mode=a.mode,distinct_antecedents=stats(rows,order),trace_sha256=save(rows,order,a.output))))
    else:
        print('chronological',stats(rows,list(range(len(rows)))),flush=True)
        for window in [16,32,64,128,256,512,1024]:
            for mode in ['count','fraction','mixed','distance']:
                order=ordered(rows,window,mode)
                print(window,mode,stats(rows,order),flush=True)
