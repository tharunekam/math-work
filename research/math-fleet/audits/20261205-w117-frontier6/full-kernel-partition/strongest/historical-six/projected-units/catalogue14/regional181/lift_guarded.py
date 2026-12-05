"""Project original ordered LRAT with signed assumptions into globally valid original-only RUP."""
from pathlib import Path
import gzip,hashlib,json,sys
n=21602
base=next(p for p in Path(__file__).resolve().parents if (p/'input/inputs/formula.cnf').is_file())
raw=(base/'input/inputs/formula.cnf').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
reference=Path(__file__).resolve().parents[1]/'canonical15-and-five-units.json'
ref=json.loads(reference.read_bytes())
roster_file=Path(__file__).resolve().parents[1]/'secondary/source-guards.json.gz'
gs=json.loads(gzip.decompress(roster_file.read_bytes()));assert len(gs)==2191
case=int(sys.argv[1]);trace=Path(sys.argv[2]);out=Path(sys.argv[3]);g=gs[case]
source=[tuple(map(int,l.split()[:-1]))for l in raw.decode().splitlines()[1:]];assert len(source)==n
original=[()]+source+[(x,) for x in g]
orig_stop=len(original)-1
db={i:c for i,c in enumerate(original)if i};adds={};empty=0
for ln in trace.read_text().splitlines():
    ns=ln.split();i=int(ns[0])
    if ns[1]=='d':
        for t in map(int,ns[2:-1]):db.pop(t,None)
        continue
    v=list(map(int,ns[1:]));k=v.index(0);c=tuple(v[:k]);hs=tuple(v[k+1:-1]);assert v[-1]==0 and hs and all(h>0 and h in db for h in hs)
    db[i]=c;adds[i]=(c,hs)
    if not c:empty=i
assert empty
active={empty};pending=[empty]
while pending:
    for h in adds[pending.pop()][1]:
        if h>orig_stop and h not in active:active.add(h);pending.append(h)
for i in sorted(active):
    c,h=adds[i];v=set(-x for x in c);done=False
    for j in h:
        row=original[j] if j<=orig_stop else adds[j][0]
        if any(x in v for x in row):continue
        free=[x for x in row if -x not in v]
        if not free:done=True;break
        assert len(free)==1,(i,j,free)
        v.add(free[0])
    assert done,(i,'original')
pure=[()]+source;remap={};same={tuple(sorted(c)):i for i,c in enumerate(pure)if i};proof=[];skip=0;reuse=0
for i in sorted(active):
    c,hs=adds[i]
    if set(g)&set(c):remap[i]=None;skip+=1;continue
    # The inputs are signed DIMACS assignments. None is an assumption; numbered entries arise from prior positive rows.
    why={x:None for x in [*g,*[-x for x in c]]};last=0
    for k in hs:
        if n<k<=orig_stop:continue
        h=k if k<=n else remap[k]
        if h is None:continue
        row=pure[h]
        if any(x in why for x in row):continue
        left=[x for x in row if -x not in why]
        if not left:last=h;break
        assert len(left)==1,(i,k,left)
        why[left[0]]=h
    assert last,(i,'lift')
    gone=set();used=set();chain=[]
    def reason(j,implied=0):
        if j in gone:return
        gone.add(j)
        for x in pure[j]:
            if x==implied:continue
            h=why[-x]
            if h is None:used.add(x)
            else:reason(h,-x)
        chain.append(j)
    reason(last)
    row=tuple(sorted(used))
    if row in same:remap[i]=same[row];reuse+=1
    else:
        idx=len(pure);remap[i]=idx;same[row]=idx;pure.append(row);proof.append([row,chain])
goal=remap[empty];assert goal and set(pure[goal])<=set(-x for x in g)
needed=set();q=[goal]
while q:
    h=q.pop()
    if h<=n or h in needed:continue
    needed.add(h);q.extend(proof[h-n-1][1])
order=sorted(needed);num={h:n+1+k for k,h in enumerate(order)}
steps=[[pure[h],[j if j<=n else num[j] for j in proof[h-n-1][1]]]for h in order]
doc={k:ref[k] for k in ['original_rows','original_sha256','original_git','canonical_guard_git','canonical_worker']}
doc.update(targets=[dict(canonical_id=case,proved_literal=None,clause_id=num[goal])],steps=steps,step_count=len(steps),hints=sum(len(h) for c,h in steps),basis='Only original and earlier positive RUP clauses',raw_sha256=hashlib.sha256(trace.read_bytes()).hexdigest(),raw_dependency_steps=len(active),satisfied_on_guard=skip,duplicate_global=reuse)
out.write_text(json.dumps(doc,separators=(',',':'))+'\n');print(case,len(active),doc['step_count'],doc['hints'],list(pure[goal]),flush=True)
