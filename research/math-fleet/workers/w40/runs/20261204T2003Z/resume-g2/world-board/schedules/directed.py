"""Slice a shared geometric propagation schedule to the original clause heads actually needed for contradiction."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json,lzma,time
from pathlib import Path
p=ArgumentParser(description=__doc__)
for t in ['cnf','seeds','trees','original','out']:p.add_argument(t,type=Path)
p.add_argument('--iterations',type=int,default=4);a=p.parse_args()
def addr(l):return 2*(abs(l)-1)+int(l>0)
rows=[tuple(addr(int(v)) for v in l.split()[:-1]) for l in a.cnf.read_text().splitlines() if l and l[0] not in 'cp']
schedule,=json.loads(lzma.decompress(a.original.read_bytes()))
initial=[0]*2080;nworlds=0;cases=0
def tree(it):
    x=next(it)
    if not x:return None,1
    y,n=tree(it);z,m=tree(it);return (addr(x),y,n,z,m),n+m
def plant(plan,start):
    if plan is None:return
    x,y,n,z,m=plan;initial[x]|=((1<<n)-1)<<start;initial[x^1]|=((1<<m)-1)<<(start+n)
    plant(y,start);plant(z,start+n)
for facts,splits in zip(a.seeds.read_text().splitlines(),a.trees.read_text().splitlines(),strict=True):
    s,t=facts.split(),splits.split();assert s[:2]==t[:2]
    it=iter(map(int,t[4:]));pl,n=tree(it);assert next(it,None) is None
    for literal in s[2:]:initial[addr(int(literal))]|=((1<<n)-1)<<nworlds
    plant(pl,nworlds);nworlds+=n;cases+=1
assert (nworlds,cases)==(17329,1899)
allw=(1<<nworlds)-1
def traverse(waves,record):
    board=initial.copy();live=allw;needs=[0]*len(initial);hist=[]
    for wi,wave in enumerate(waves):
        for j,slotset in wave:
            if not live:break
            c=rows[j];f=[board[x^1] for x in c];events=[]
            for slot,x in enumerate(c):
                if not (slotset>>slot)&1:continue
                mask=live
                for h,bits in enumerate(f):
                    if slot!=h:mask&=bits
                new=mask&~board[x]
                if new:
                    board[x]|=new;events.append((slot,new))
                    lost=new&board[x^1]&live
                    if lost:
                        live^=lost;needs[x]|=lost;needs[x^1]|=lost
            if record and events:hist.append((wi,j,events))
    assert live==0,live.bit_count()
    return needs,hist
def slice_heads(waves):
    needed,hist=traverse(waves,True);out=[[] for _ in waves];inferences=0
    for wi,j,events in reversed(hist):
        c=rows[j];slotset=0
        for k,fresh in reversed(events):
            x=c[k];used=needed[x]&fresh
            if not used:continue
            needed[x]^=used;inferences+=used.bit_count();slotset|=1<<k
            for l,y in enumerate(c):
                if l!=k:needed[y^1]|=used
        if slotset:out[wi].append([j,slotset])
    assert all((x&~b)==0 for x,b in zip(needed,initial))
    return [list(reversed(w)) for w in out],inferences
def stats(waves):
    fixed={}
    for wave in waves:
        for j,hd in wave:fixed[j]=fixed.get(j,0)|hd
    return dict(steps=sum(map(len,waves)),attempted_heads=sum(len(rows[j]) for w in waves for j,_ in w),
                selected_heads=sum(k.bit_count() for w in waves for j,k in w),
                static_heads=sum(fixed[j].bit_count() for w in waves for j,_ in w),
                multi_head_visits=sum(k&(k-1)!=0 for w in waves for _,k in w),
                row_shapes=dict(sorted(Counter(f'{len(rows[j])}/{k.bit_count()}' for j,k in fixed.items()).items())))
started=time.monotonic();waves=[[[j,(1<<len(rows[j]))-1] for j in wave] for wave in schedule];history=[]
for iteration in range(a.iterations):
    new,used=slice_heads(waves);history.append(dict(iteration=iteration+1,world_inferences=used,**stats(new)))
    print(history[-1],flush=True)
    if new==waves:break
    waves=new
# Independent replay only uses selected direction(s); neither backward dependencies nor saved row completions are used.
traverse(waves,False)
a.out.mkdir(exist_ok=True,parents=True)
raw=json.dumps(waves,separators=(',',':')).encode();archive=lzma.compress(raw,preset=7);(a.out/'directed.json.xz').write_bytes(archive)
summary={'scope':'Selected original clause head(s) at each ordered visit. All 17,329 terminal worlds refuted in a fresh forward pass. The independent Lean theorem covers arbitrary directions.','worlds':nworlds,'pairs':cases,'row_count':len(set(j for w in waves for j,_ in w)),'waves':len(waves),'statistics':history,'seconds':round(time.monotonic()-started,3),'inputs':{p.name:sha256(p.read_bytes()).hexdigest() for p in [a.cnf,a.seeds,a.trees,a.original]},'sha256':sha256(raw).hexdigest(),'archive_sha256':sha256(archive).hexdigest(),'archive_bytes':len(archive)}
(a.out/'directed-summary.json').write_text(json.dumps(summary,indent=2)+'\n')
