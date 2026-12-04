"""Independent direct reconstruction of all locked four-label tetrahedron relations."""
from collections import Counter,defaultdict
from itertools import product
from pathlib import Path
import hashlib,json
root=Path(__file__).parent
FACES=((3,4,5),(1,2,5),(0,2,4),(0,1,3))
def norm(v):
    s=next((1 if x>0 else -1 for x in v if x),1)
    return tuple(s*x for x in v),s
def main():
    raw=json.loads((root/'full-catalog-input.json').read_text());ts=list(map(tuple,raw['types']));ix={v:i for i,v in enumerate(ts)}
    expected={norm(v)[0]for v in product(range(-3,4),repeat=4)if sum(map(abs,v))==3}
    expected|={tuple(2 if i==j else 0 for i in range(4))for j in range(4)}
    assert set(ts)==expected and len(ts)==48
    face={}
    for q in product(range(-4,5),repeat=3):
        live=[(i,s*x)for i,(s,x)in enumerate(zip((1,-1,1),q))if x]
        groups=defaultdict(list)
        for i,x in live:groups[abs(x)].append((i,1 if x>0 else -1))
        if len(live)==1 or(len(live)==2 and len(groups)!=1):continue
        repeated=[]
        if len(live)==3:
            if any(len({s for i,s in g})>1 for g in groups.values()):continue
            for g in groups.values():repeated +=[(g[0][0],i)for i,s in g[1:]]
        ordinary=(live[0][0],live[1][0],live[0][1]+live[1][1]!=0)if len(live)==2 else None
        value=tuple(sum(s for i,s in groups.get(j,[]))for j in range(1,5));v,s=norm(value)
        face[q]=(repeated,ordinary,None if not any(v)else(ix[v],s))
    counts=Counter();relations=defaultdict(set)
    for labels in product(range(-4,5),repeat=6):
        data=[face.get(tuple(labels[j]for j in f))for f in FACES]
        if any(x is None for x in data):continue
        counts['face_conditions']+=1
        blocks=[{i}for i in range(6)]
        for f,(pairs,ordinary,val)in zip(FACES,data):
            for a,b in pairs:
                a,b=f[a],f[b];ga=next(g for g in blocks if a in g);gb=next(g for g in blocks if b in g)
                if ga is not gb:ga.update(gb);blocks.remove(gb)
        owner={j:i for i,g in enumerate(blocks)for j in g};seen={};valid=True
        for f,(_,ordinary,val)in zip(FACES,data):
            if ordinary is None:continue
            a,b,bad=ordinary;key=tuple(sorted((owner[f[a]],owner[f[b]])))
            if(key[0]==key[1]and bad)or(key in seen and(bad or seen[key])):valid=False;break
            seen[key]=bad
        if not valid:continue
        counts['balanced_group_conditions']+=1
        r=[0]*48;mask=0
        for om,(_,_,val)in enumerate(data):
            if val is None:continue
            i,s=val;r[i]+=(-1)**om*s;mask|=1<<i
        if any(r):
            counts['nonzero_relations']+=1
            assert all(sum(r[i]*ts[i][j]for i in range(48))==0 for j in range(4))
            relations[norm(r)[0]].add(mask)
    original={tuple(r):set(ms)for r,ms in raw['relations']}
    assert relations==original
    out={'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'input_sha256':hashlib.sha256((root/'full-catalog-input.json').read_bytes()).hexdigest(),'physical_assignments':9**6,'counts':counts,'types':48,'relation_signatures':len(relations),'all_signed_relations_and_original_face_masks_equal':True}
    (root/'catalog-receipt.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out))
if __name__=='__main__':main()
