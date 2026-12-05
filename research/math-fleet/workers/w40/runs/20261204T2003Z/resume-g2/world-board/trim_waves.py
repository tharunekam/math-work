"""Backward-slice 17,329 concurrent unit refutations, then replay only the selected geometric clause visits."""
from pathlib import Path
import argparse,hashlib,json,lzma,subprocess,time
p=argparse.ArgumentParser(description=__doc__)
for n in ['cnf','seeds','trees','cores','out']:p.add_argument(n,type=Path)
p.add_argument('--width',type=int,default=1899)
a=p.parse_args();a.out.mkdir(exist_ok=True,parents=True);begin=time.monotonic();width=a.width
def var(x):return 2*(abs(x)-1)+int(x>0)
rows=[tuple(map(var,map(int,l.split()[:-1]))) for l in a.cnf.read_text().splitlines() if l and l[0] not in 'cp']
def parse(it):
    x=next(it)
    if not x:return None,1
    left,n=parse(it);right,m=parse(it);return (var(x),left,n,right,m),n+m
def seed(t,i,v):
    if t is not None:
        x,l,n,r,m=t;v[x]|=((1<<n)-1)<<i;v[x^1]|=((1<<m)-1)<<(i+n)
        seed(l,i,v);seed(r,i+n,v)
def step(c,board,live):
    if len(c)==1:return (live,)
    if len(c)==2:return (board[c[1]^1]&live,board[c[0]^1]&live)
    x,y,z,*other=c;f,g,h=board[x^1],board[y^1],board[z^1]
    if not other:return (g&h&live,f&h&live,f&g&live)
    k=board[other[0]^1];fg=f&g&live;hk=h&k&live
    return (g&hk,f&hk,fg&k,fg&h)
sets=[list(map(int,l.split())) for l in a.cores.read_text().splitlines()]
forests=[(parse(iter(map(int,l.split()[4:])))) for l in a.trees.read_text().splitlines()]
facts=[list(map(var,map(int,l.split()[2:]))) for l in a.seeds.read_text().splitlines()]
def retain(start,stop):
    board=[0]*2080;worlds=0;pool=set()
    for i in range(start,stop):
        tree,n=forests[i]
        for x in facts[i]:board[x]|=((1<<n)-1)<<worlds
        seed(tree,worlds,board);worlds+=n;pool.update(sets[i])
    initial=board.copy();allw=(1<<worlds)-1;live=allw;needed=[0]*2080;history=[];visits=0;modeled=list(sorted(pool))
    for wave in range(100):
        if not live:break
        for j in modeled:
            if not live:break
            c=rows[j];new_values=step(c,board,live);events=[]
            for x,new in zip(c,new_values):
                fresh=new&~board[x]
                if not fresh:continue
                board[x]|=fresh;events.append((x,fresh))
                dead=fresh&board[x^1]&live
                if dead:needed[x]|=dead;needed[x^1]|=dead;live^=dead
            if events:history.append((wave,j,events))
            visits+=1
    assert not live
    chosen={};touched=0
    for wave,j,events in reversed(history):
        c=rows[j];retain_row=False
        for x,fresh in reversed(events):
            keep=needed[x]&fresh
            if not keep:continue
            touched+=keep.bit_count();needed[x]^=keep;retain_row=True
            for y in c:
                if y!=x:needed[y^1]|=keep
        if retain_row:chosen.setdefault(wave,[]).append(j)
    assert all(x&~y==0 for x,y in zip(needed,initial))
    schedule=[list(reversed(chosen.get(w,[]))) for w in range(max(chosen)+1)]
    # Replay independently from original assignments, without the saved history or selected world masks.
    board=initial.copy()
    for wave in schedule:
        for j in wave:
            c=rows[j];values=step(c,board,allw)
            for x,v in zip(c,values):board[x]|=v
    bad=0
    for k in range(0,2080,2):bad|=board[k]&board[k+1]
    assert bad&allw==allw
    return schedule,{'worlds':worlds,'pairs':stop-start,'unique_seed_rows':len(pool),'all_visits':visits,'active_visits':len(history),'selected_visits':sum(map(len,schedule)),'used_clauses':len(set().union(*map(set,schedule))),'selected_world_inferences':touched}
plans=[];details=[]
for start in range(0,len(facts),width):
    schedule,report=retain(start,min(len(facts),start+width));plans.append(schedule);details.append(report)
data=json.dumps(plans,separators=(',',':')).encode();archive=lzma.compress(data,preset=6);(a.out/'schedule.json.xz').write_bytes(archive)
rec={'inputs':{f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in [a.cnf,a.seeds,a.trees,a.cores]},'width':width,'groups':len(plans),'totals':{k:sum(v[k] for v in details) for k in details[0]},'group_statistics':details,'schedule_sha256':hashlib.sha256(data).hexdigest(),'archive_sha256':hashlib.sha256(archive).hexdigest(),'compressed_bytes':len(archive),'seconds':round(time.monotonic()-begin,3)}
(a.out/'summary.json').write_text(json.dumps(rec,indent=2)+'\n');print(rec['totals'],rec['compressed_bytes'],flush=True)
