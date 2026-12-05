"""Test the two catalogued STS(13) point configurations in finite projective planes."""
from itertools import combinations, product
from pathlib import Path
from hashlib import sha256
import json,re,sys
PIN='3c3878855f3715d60b2cc58bc3adf8585ac5015550c312f82fbfe93457541ea2'

def catalog(path):
    raw=path.read_bytes()
    assert sha256(raw).hexdigest()==PIN
    ans=[]
    for seg in re.findall(r'blocks := (.*?)isBinary',raw.decode('ascii'),re.S):
        ans.append([tuple(sorted(int(x)-1 for x in t)) for t in re.findall(r'\[\s*(\d+),\s*(\d+),\s*(\d+)\s*\]',seg)])
    assert len(ans)==2
    return ans

def plane(q):
    pts=[(1,i,j) for i,j in product(range(q),repeat=2)]+[(0,1,i) for i in range(q)]+[(0,0,1)]
    pos={b:i for i,b in enumerate(pts)}
    def join(i,j):
        a,b,c=pts[i];x,y,z=pts[j]
        cross=[(b*z-c*y)%q,(c*x-a*z)%q,(a*y-b*x)%q]
        f=pow(next(t for t in cross if t),-1,q)
        return pos[tuple(t*f%q for t in cross)]
    # A nonzero normal modulo a scalar indexes a projective line.
    linebits=[sum(1<<i for i,p in enumerate(pts) if sum(x*y for x,y in zip(p,norm))%q==0) for norm in pts]
    pairlines=[[0]*len(pts) for _ in pts]
    for i,j in combinations(range(len(pts)),2):
        pairlines[i][j]=pairlines[j][i]=linebits[join(i,j)]
    basis=tuple(pos[v] for v in [(1,0,0),(0,1,0),(0,0,1),(1,1,1)])
    return pts,pairlines,basis

def decide(triples,pg,want=1):
    pts,lines,basis=pg
    tri={frozenset(t) for t in triples}
    frame=next(f for f in combinations(range(13),4) if all(frozenset(t) not in tri for t in combinations(f,3)))
    initial=dict(zip(frame,basis))
    nodes=failed=0;best=4;out=[]
    def solve(values,allbits):
        nonlocal nodes,failed,best
        nodes+=1;best=max(best,len(values))
        if len(values)==13:
            out.append([values[p] for p in range(13)])
            return
        domains={u:allbits for u in range(13) if u not in values}
        for i,j in combinations(values,2):
            bit=lines[values[i]][values[j]];third=next(u for u in range(13) if frozenset([i,j,u]) in tri)
            for u in domains:domains[u]&=bit if u==third else ~bit
        u=min(domains,key=lambda k:domains[k].bit_count())
        d=domains[u]
        if not d:failed+=1
        while d and len(out)<want:
            b=d&-d;d^=b;v=b.bit_length()-1
            values[u]=v;solve(values,allbits^b);del values[u]
    solve(initial,((1<<len(pts))-1)^sum(1<<v for v in basis))
    return dict(frame=frame,normalized_nodes=nodes,empty_domain_leaves=failed,max_points_assigned=best,solutions=out)
if __name__=='__main__':
    q=int(sys.argv[1]);designs=catalog(Path(sys.argv[2]));pg=plane(q)
    print(json.dumps({'prime':q,'catalog':PIN,'projective_points':len(pg[0]),'sts13_results':[decide(t,pg) for t in designs]},indent=2))
