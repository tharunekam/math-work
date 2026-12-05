"""Find four-rooted-plane signed tetrahedra that already force fourteen points."""
from itertools import combinations
from pathlib import Path
from collections import Counter
import json, random, sys

def load_tables(root):
    blocks = [list(map(int, r.split())) for r in (root/'directions.txt').read_text().splitlines()]
    lines = [list(map(int, r.split())) for r in (root/'ambient-lines.txt').read_text().splitlines()]
    third = {}
    for l in lines:
        for i,j,k in [(0,1,2),(0,2,1),(1,2,0)]:
            a,b,c=l[i],l[j],l[k]
            assert (a,b) not in third
            third[a,b] = third[b,a] = c
    own={}
    for i, b in enumerate(blocks):
        for a,c in combinations(b,2):
            assert (a,c) not in own
            own[a,c]=own[c,a]=i
    def block(a,b): return own.get(((a+1)//2,(b+1)//2))
    return blocks,lines,third,block

def find(root):
    blocks,lines,third,block=load_tables(root)
    witnesses={}
    count=0
    for x,y,z in combinations(range(1,133),3):
        a,b,c=third.get((x,y),0),third.get((x,z),0),third.get((y,z),0)
        if not a or not b or not c or len({a,b,c,x,y,z})!=6:continue
        B,C,D=block(x,y),block(x,z),block(y,z); A=block(a,b)
        if A is None or len({A,B,C,D})!=4:continue
        if A!=block(a,c) or A!=block(b,c) or third[a,b]==c:continue
        # B contains x,y,a; C contains x,z,b; D contains y,z,c.
        # A contains a,b,c, which are noncollinear there.
        # Seed a,b,x forces y in B and z in C and consequently c in D.
        # x lies outside A, since A,B,C have different intersection directions.
        if (x+1)//2 in blocks[A]: continue
        count+=1
        t=tuple(sorted([A,B,C,D]))
        if t not in witnesses:
            witnesses[t]=(A,B,C,D,x,y,z,a,b,c)
    return blocks,lines,third,block,witnesses,count

def pack(edges,n,iters,seed):
    r=random.Random(seed); edges=sorted(edges); best=[]
    masks=[sum(1<<x for x in e) for e in edges]; full=(1<<n)-1
    for turn in range(iters):
        order=list(range(len(edges))); r.shuffle(order)
        kept=r.sample(best,r.randrange(max(0,len(best)-14),len(best))) if turn%5 and best else []
        board=full
        for i in kept: board ^= masks[i]
        greedy=kept.copy(); unused=board
        for i in order:
            if masks[i]&unused==masks[i]:
                greedy.append(i);unused^=masks[i]
        if len(greedy)>len(best):best=greedy
        if len(best)==n//4:break
        # Re-open a random neighborhood of the best partial matching; try
        # exact cover there with precisely n mod 4 uncovered rooted planes.
        kept=r.sample(best,max(0,len(best)-r.randrange(7,15)))
        board=full
        for i in kept:board^=masks[i]
        inc=[[] for _ in range(n)]
        for i in order:
            if board&masks[i]==masks[i]:
                for x in edges[i]:inc[x].append(i)
        limit=[3500];sol=[]
        def search(rem,holes):
            limit[0]-=1
            if limit[0]<0:return False
            if rem.bit_count()==holes:return True
            cand=None;k=-1;t=rem
            while t:
                bit=t&-t;t^=bit;x=bit.bit_length()-1
                opts=[i for i in inc[x] if masks[i]&rem==masks[i]]
                if cand is None or len(opts)<len(cand):
                    cand,k=opts,x
                    if not opts:break
            for i in cand:
                sol.append(i)
                if search(rem^masks[i],holes):return True
                sol.pop()
            if holes and search(rem^(1<<k),holes-1):return True
            return False
        if search(board,n%4):
            best=kept+sol;break
    return [edges[i] for i in sorted(best)]

def certificate(w,blocks,third,block):
    A,B,C,D,x,y,z,a,b,c=w
    seed=[a,b,x];points=seed.copy();steps=[]
    def add(u,v,t,g):
        assert u in points and v in points and t not in points and third[u,v]==t
        if 0 not in (u,v,t): assert block(u,v)==g
        else:assert g==-1
        points.append(t);steps.append([u,v,t,g])
    add(a,x,y,B);add(b,x,z,C);add(y,z,c,D)
    plane={0}|{2*d-j for d in blocks[A] for j in (0,1)}
    assert {a,b,c}<=plane and x not in plane and third[a,b]!=c
    while not plane<=set(points):
        for u,v in combinations(tuple(p for p in points if p in plane),2):
            t=third[u,v]
            if t not in points:
                add(u,v,t,A if 0 not in (u,v,t) else -1)
    assert len(set(points))>=14
    return {'planes':list(sorted((A,B,C,D))),'tetrahedron':list(w),'seed':seed,'steps':steps,'closure_at_least':len(set(points))}

def run(n,iterations=1000):
    root=Path('../model'+n+'/model');blocks,lines,third,block,ws,count=find(root)
    print(n,"supports",len(ws),"triples",count,flush=True)
    matches=pack(ws,len(blocks),iterations,24713+sum(map(ord,n)))
    out={'model':n,'rooted_planes':len(blocks),'signed_open_tetrahedra':count,'distinct_four_block_supports':len(ws),'disjoint_certificates':[certificate(ws[s],blocks,third,block) for s in matches]}
    Path(n+'-tetrahedra.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(n,count,len(ws),len(matches),flush=True)

if __name__=='__main__':
    for n in sys.argv[1:]:run(n)
