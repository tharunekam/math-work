"""Propagate many geometric cases at once with one bit per terminal world and globally valid clauses."""
from pathlib import Path
import argparse,hashlib,json,time
p=argparse.ArgumentParser(description=__doc__)
for n in ['cnf','seeds','trees','cores','output']:p.add_argument(n,type=Path)
p.add_argument('--group',type=int,default=1899);p.add_argument('--remaining-only',action='store_true')
a=p.parse_args()
def signed(l):return 2*(abs(l)-1)+int(l>0)
rows=[tuple(signed(int(l)) for l in ln.split()[:-1]) for ln in a.cnf.read_text().splitlines() if ln and ln[0] not in 'cp']
def parse(it):
    x=next(it)
    if not x:return None,1
    l,n=parse(it);r,m=parse(it)
    return (signed(x),l,n,r,m),n+m
def plant(t,start):
    if t is None:return
    x,l,n,r,m=t
    values[x]|=((1<<n)-1)<<start
    values[x^1]|=((1<<m)-1)<<(start+n)
    plant(l,start);plant(r,start+n)
inputs=[]
for seedline,tree,core in zip(*[f.read_text().splitlines() for f in [a.seeds,a.trees,a.cores]],strict=True):
    t=tree.split();s=seedline.split();assert s[:2]==t[:2]
    plan,count=parse(iter(map(int,t[4:])))
    if not a.remaining_only or count>1:inputs.append((tuple(signed(int(l)) for l in s[2:]),plan,count,tuple(map(int,core.split()))))
runs=[];started=time.monotonic()
for begin in range(0,len(inputs),a.group):
    chunk=inputs[begin:begin+a.group];values=[0]*2080;worlds=0;union=set()
    for seeds,plan,n,indices in chunk:
        worlds_mask=((1<<n)-1)<<worlds
        for lit in seeds:values[lit]|=worlds_mask
        plant(plan,worlds);worlds+=n;union.update(indices)
    allw=(1<<worlds)-1;live=allw;changes=[];cs=[(i,rows[i]) for i in sorted(union)]
    for step in range(80):
        active=[];start_live=live.bit_count()
        for ix,c in cs:
            if len(c)==1:
                x,=c;hs=(live,)
            elif len(c)==2:
                x,y=c;hs=(values[y^1]&live,values[x^1]&live)
            elif len(c)==3:
                x,y,z=c;f,g,h=values[x^1],values[y^1],values[z^1];hs=(g&h&live,f&h&live,f&g&live)
            else:
                x,y,z,w=c;f,g,h,k=values[x^1],values[y^1],values[z^1],values[w^1];fg=f&g;hk=h&k;hs=(g&hk&live,f&hk&live,fg&k&live,fg&h&live)
            changed=False
            for lit,possible in zip(c,hs):
                fresh=possible & ~values[lit]
                if fresh:
                    changed=True;values[lit]|=fresh;live&=~(fresh&values[lit^1])
            if changed:active.append(ix)
        changes.append((start_live-live.bit_count(),len(active)))
        if live==0:break
        if not active:raise RuntimeError(f'{live.bit_count()} terminal worlds still live')
    assert live==0,begin
    runs.append({'worlds':worlds,'pairs':len(chunk),'distinct_clauses':len(cs),'passes':len(changes),'active_rows':sum(n for _,n in changes),'all_visits':len(cs)*len(changes),'progress':changes})
data={'scope':'Shared geometric row pool for all terminal assignments in each batch. Every forced literal is computed from the other falsified literals in its original clause. A world terminates only when both signs of the same variable were derived. Independent numeric experiment.','group':a.group,'residual_only':a.remaining_only,'inputs':{f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in [a.cnf,a.seeds,a.trees,a.cores]},'groups':len(runs),'total':{k:sum(r[k] for r in runs) for k in ['pairs','worlds','distinct_clauses','active_rows','all_visits']},'seconds':round(time.monotonic()-started,3),'runs':runs}
a.output.write_text(json.dumps(data,indent=2)+'\n');print(data['total'],data['seconds'])
