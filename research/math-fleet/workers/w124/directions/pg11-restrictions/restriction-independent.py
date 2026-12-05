"""An independent coordinate search using determinants and a fixed insertion order."""
from itertools import combinations,product
from pathlib import Path
import re,json,sys
from hashlib import sha256

def test(t,prime,ground=None,limit=None):
    ground=tuple(range(13)) if ground is None else tuple(ground)
    # Use the normalization with last nonzero coordinate 1.
    pts=[(a,b,1) for a,b in product(range(prime),repeat=2)]+[(a,1,0) for a in range(prime)]+[(1,0,0)]
    def det(a,b,c):
        x,y,z=a;u,v,w=b;p,q,r=c
        return (x*(v*r-w*q)-y*(u*r-w*p)+z*(u*q-v*p))%prime
    # Choose a different ordered projective frame and a static insertion
    # order favoring determined positive incidences rather than shrinking domains.
    frames=[f for f in combinations(ground,4) if all(tuple(z) not in t for z in combinations(f,3))]
    frame=frames[len(frames)//2]
    known=list(frame);todo=[]
    while len(known)<len(ground):
        options=[x for x in reversed(ground) if x not in known]
        nxt=max(options,key=lambda x:sum(tuple(sorted([x,*p])) in t for p in combinations(known,2)))
        todo.append(nxt);known.append(nxt)
    placed=dict(zip(frame,[(0,0,1),(0,1,0),(1,0,0),(1,1,1)]))
    nodes=leaves=0;solutions=[]
    def rec(i):
        nonlocal nodes,leaves
        nodes+=1
        if i==len(todo):solutions.append(dict(placed));return
        k=todo[i];new=0
        for coord in pts:
            if limit is not None and len(solutions)>=limit:break
            if coord in placed.values():continue
            if all((det(placed[a],placed[b],coord)==0)==(tuple(sorted((a,b,k))) in t) for a,b in combinations(placed,2)):
                new+=1;placed[k]=coord;rec(i+1);del placed[k]
        if not new:leaves+=1
    rec(0)
    return {'frame':frame,'insertion_order':todo,'nodes':nodes,'empty_leaves':leaves,'representations':len(solutions)}

def main(f,prime):
    raw=f.read_bytes()
    # Each of the design records supplies all 26 triples, and each of its
    # pairs must occur once; this independently validates the parsed source.
    groups=re.findall(r'blocks\s*:=\s*\[(.*?)\]\s*,\s*isBinary',raw.decode(),re.S)
    ts=[]
    for g in groups:
        triples={tuple(sorted(int(u)-1 for u in v)) for v in re.findall(r'\[\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*\]',g)}
        assert len(triples)==26 and len({p for r in triples for p in combinations(r,2)})==78
        ts.append(triples)
    assert len(ts)==2
    results=[]
    for t in ts:
        upper=[]
        for deleted in combinations(range(13),2):
            ground=sorted(set(range(13))-set(deleted))
            k=test(t,prime,ground,limit=1)
            assert not k['representations']
            upper.append(k['nodes'])
        results.append({'eleven_point_restrictions_tested':len(upper),'representable':0,'total_nodes':sum(upper)})
    return {'catalog':sha256(raw).hexdigest(),'prime':prime,'results':results}
if __name__=='__main__':print(json.dumps(main(Path(sys.argv[1]),11),indent=2))
