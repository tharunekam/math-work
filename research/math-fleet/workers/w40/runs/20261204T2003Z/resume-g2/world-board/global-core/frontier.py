"""Prefer geometric clause visits that simultaneously advance many still-live terminal worlds."""
import argparse,hashlib,json,lzma,time,collections
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for name in ['cnf','worlds','pool','out']:p.add_argument(name,type=Path)
p.add_argument('--divisor',type=int,default=8);p.add_argument('--min-batch',type=int,default=64)
p.add_argument('--order',choices=['ordinal','highest','width'],default='highest')
a=p.parse_args();a.out.mkdir(exist_ok=True,parents=True);start=time.monotonic()
def address(l):return 2*(abs(l)-1)+int(l>0)
raw=[tuple(address(int(l)) for l in line.split()[:-1]) for line in a.cnf.read_text().splitlines() if line and line[0] not in 'pc']
pool=list(map(int,a.pool.read_text().split()));occ=[set() for _ in range(2080)]
for i in pool:
    for l in raw[i]:occ[l^1].add(i)
facts=a.worlds.read_text().splitlines();assert len(facts)==17329
initial=[0]*2080
for w,seed in enumerate(facts):
    for l in seed.split()[1:]:initial[address(int(l))]|=1<<w
allmask=(1<<len(facts))-1
def eval_clause(ls,b,live):
    if len(ls)==1:return (live,)
    if len(ls)==2:return (b[ls[1]^1]&live,b[ls[0]^1]&live)
    x,y,z,*tail=ls;f,g,h=b[x^1],b[y^1],b[z^1]
    if not tail:return (g&h&live,f&h&live,f&g&live)
    k=b[tail[0]^1];fg=f&g&live;hk=h&k&live;return (g&hk,f&hk,fg&k,fg&h)
board=initial.copy();live=allmask;needed=[0]*2080;history=[];dirty=set(pool);deferred={};epochs=0;score_calls=0
while live:
    epochs+=1
    for i in dirty:
        ls=raw[i]
        fresh=sum((x&~board[l]).bit_count() for l,x in zip(ls,eval_clause(ls,board,live)))
        if fresh:deferred[i]=fresh
        else:deferred.pop(i,None)
    score_calls+=len(dirty);dirty=set()
    if not deferred:raise RuntimeError(f'{live.bit_count()} unrefuted terminal worlds')
    sorted_score=sorted(deferred.values(),reverse=True)
    threshold=max(1,min(max(1,sorted_score[0]//a.divisor),sorted_score[min(len(sorted_score)-1,a.min_batch-1)]))
    batch=[i for i,s in deferred.items() if s>=threshold]
    if a.order=='highest':batch.sort(key=lambda i:(-deferred[i],len(raw[i]),i))
    elif a.order=='width':batch.sort(key=lambda i:(len(raw[i]),-deferred[i],i))
    else:batch.sort()
    # A cleared world can make cached scores stale. Each selected visit uses fresh current data.
    for i in batch:
        if not live:break
        ls=raw[i];deferred.pop(i,None);out=eval_clause(ls,board,live);events=[]
        for lit,mask in zip(ls,out):
            new=mask & ~board[lit]
            if not new:continue
            board[lit]|=new;events.append((lit,new))
            dirty.update(occ[lit])
            killed=new&board[lit^1]&live
            if killed:needed[lit]|=killed;needed[lit^1]|=killed;live^=killed
        if events:history.append((i,events))
    if epochs>15000:raise RuntimeError('failed to terminate')
gather=[];inferences=0
for i,events in reversed(history):
    keep=False
    for lit,new in reversed(events):
        required=needed[lit]&new
        if not required:continue
        inferences+=required.bit_count();needed[lit]^=required;keep=True
        for rhs in raw[i]:
            if rhs!=lit:needed[rhs^1]|=required
    if keep:gather.append(i)
assert all(not (m&~n) for m,n in zip(needed,initial));actual=list(reversed(gather))
# Start over from the geometric root assignments, and run only original rows in the chosen order.
board=initial.copy()
for i in actual:
    bits=eval_clause(raw[i],board,allmask)
    for l,v in zip(raw[i],bits):board[l]|=v
contradictions=0
for i in range(0,2080,2):contradictions|=board[i]&board[i+1]
assert contradictions&allmask==allmask
# Preserve arbitrary order, including repetitions, by using strictly increasing runs.
runs=[[]]
for i in actual:
    if runs[-1] and i<=runs[-1][-1]:runs.append([])
    runs[-1].append(i)
payload=json.dumps([runs],separators=(',',':')).encode();archive=lzma.compress(payload,preset=6);(a.out/'schedule.json.xz').write_bytes(archive)
report={'strategy':vars(a)|{},'cases':1899,'worlds':len(facts),'score_evaluations':score_calls,'epochs':epochs,'history_visits':len(history),'selected_visits':len(actual),'runs':len(runs),'used_rows':len(set(actual)),'selected_world_inferences':inferences,'seconds':round(time.monotonic()-start,3),'schedule_sha256':hashlib.sha256(payload).hexdigest(),'archive_sha256':hashlib.sha256(archive).hexdigest(),'archive_bytes':len(archive),'source_sha256':{k.name:hashlib.sha256(k.read_bytes()).hexdigest() for k in [a.cnf,a.worlds,a.pool]}}
report['strategy']={k:v for k,v in report['strategy'].items() if not isinstance(v,Path)}
(a.out/'summary.json').write_text(json.dumps(report,indent=2)+'\n');print(report,flush=True)
