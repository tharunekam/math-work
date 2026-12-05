"""Delay a geometric clause until much of its required world set can be checked in one visit."""
from collections import defaultdict
from pathlib import Path
import argparse,hashlib,json,lzma,sys,time
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'directional'))
from slice_directions import addr,outputs

def parse():
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('cnf','worlds','schedule','out'):p.add_argument(k,type=Path)
    p.add_argument('--percent',type=int,default=55)
    p.add_argument('--batch',type=int,default=256)
    p.add_argument('--minimum',type=int,default=0)
    return p.parse_args()

def forward(initial,rows,program,full):
    board=initial.copy();alive=full;need=[0]*len(board);history=[]
    for j in program:
        if not alive:break
        additions=[]
        for lit,mask in zip(rows[j],outputs(rows[j],board,alive),strict=True):
            new=mask & ~board[lit]
            if not new:continue
            additions.append((lit,new));board[lit]|=new
            conflict=new & board[lit^1] & alive
            need[lit]|=conflict;need[lit^1]|=conflict;alive^=conflict
        if additions:history.append((j,additions))
    assert not alive
    goals={};selected=[]
    for j,additions in reversed(history):
        retain=False
        for literal,new in reversed(additions):
            used=need[literal]&new
            if not used:continue
            retain=True;need[literal]^=used
            goals[j,literal]=goals.get((j,literal),0)|used
            for src in rows[j]:
                if src!=literal:need[src^1]|=used
        if retain:selected.append(j)
    assert all(n&~g==0 for n,g in zip(need,initial,strict=True))
    return goals,list(reversed(selected))

def plan(initial,rows,goals,full,percent,batch,minimum):
    active=full;board=initial.copy();path=[];rounds=0
    todo=defaultdict(dict)
    for (j,l),bits in goals.items():todo[j][l]=bits
    while active:
        rounds+=1
        choices=[]
        for j,wants in list(todo.items()):
            residual={l:(bits & active & ~board[l]) for l,bits in wants.items()}
            total=sum(m.bit_count() for m in residual.values())
            if not total:
                del todo[j];continue
            possible=outputs(rows[j],board,active)
            count=sum((bits&residual.get(l,0)).bit_count() for l,bits in zip(rows[j],possible))
            if count:choices.append((count*100//total,count,j))
        assert choices,(rounds,active.bit_count())
        limit=min(percent,max(s for s,_,_ in choices))
        if minimum:
            scores=sorted((score for score,_,_ in choices),reverse=True)
            limit=min(limit,scores[min(minimum,len(scores))-1])
        selected=sorted((v for v in choices if v[0]>=limit),key=lambda a:(-a[1],-a[0],a[2]))[:batch]
        for _,__,j in sorted(selected,key=lambda a:a[2]):
            if not active:break
            path.append(j)
            for l,m in zip(rows[j],outputs(rows[j],board,active),strict=True):
                board[l]|=m
                active &= ~(m&board[l^1])
    return path,rounds

def main():
    a=parse();t=time.monotonic();a.out.mkdir(exist_ok=True,parents=True)
    rows=[tuple(addr(int(x)) for x in line.split()[:-1]) for line in a.cnf.read_text().splitlines() if line and line[0] not in 'cp']
    worlds=a.worlds.read_text().splitlines();initial=[0]*2080;full=(1<<len(worlds))-1
    for i,world in enumerate(worlds):
        for l in world.split()[1:]:initial[addr(int(l))]|=1<<i
    waves=json.loads(lzma.decompress(a.schedule.read_bytes()))[0]
    input_program=[j for w in waves for j in w]
    goals,_=forward(initial,rows,input_program,full)
    path,rounds=plan(initial,rows,goals,full,a.percent,a.batch,a.minimum)
    _,pruned=forward(initial,rows,path,full)
    board=initial.copy()
    for j in pruned:
        for l,m in zip(rows[j],outputs(rows[j],board,full),strict=True):board[l]|=m
    closed=0
    for j in range(0,2080,2):closed|=board[j]&board[j^1]
    assert closed==full
    paths=[[]]
    for j in pruned:
        if paths[-1] and paths[-1][-1]>=j:paths.append([])
        paths[-1].append(j)
    raw=json.dumps([paths],separators=(',',':')).encode();packed=lzma.compress(raw)
    (a.out/'schedule.json.xz').write_bytes(packed)
    h=lambda b:hashlib.sha256(b).hexdigest()
    r=dict(worlds=len(worlds),closed=closed.bit_count(),initial_visits=len(input_program),visits=len(pruned),before_pruning=len(path),rows=len(set(pruned)),runs=len(paths),passes=rounds,percent=a.percent,batch=a.batch,minimum=a.minimum,seconds=round(time.monotonic()-t,3),archive_bytes=len(packed),sha256=h(raw),archive_sha256=h(packed),inputs={p.name:h(p.read_bytes()) for p in (a.cnf,a.worlds,a.schedule)})
    (a.out/'summary.json').write_text(json.dumps(r,indent=2)+'\n');print(r,flush=True)

if __name__=='__main__':main()
