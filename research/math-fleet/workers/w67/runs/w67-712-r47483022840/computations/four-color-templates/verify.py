"""Verify every 4-color score certificate by explicit coloring and integer arithmetic."""
import argparse,gzip,hashlib,itertools,json,math
from pathlib import Path

def verify(path):
    raw=path.read_bytes()
    if path.suffix=='.gz':raw=gzip.decompress(raw)
    packet=json.loads(raw);n=packet['n'];assert n==4 and packet['missing']==[]
    words=[word for word in itertools.combinations_with_replacement(range(n),3) if len(set(word))>=2]
    lookup={word:1<<i for i,word in enumerate(words)}
    forbidden=set()
    for colors in itertools.combinations_with_replacement(range(n),4):
        faces=[lookup.get(colors[:i]+colors[i+1:]) for i in range(4)]
        if all(faces):forbidden.add(sum(set(faces)))
    triples=list(itertools.combinations(range(n),3));pairs=list(itertools.combinations(range(n),2))
    seen={};nodes=leaves=0;depth=0
    for arrows,mask,tree in packet['rows']:
        assert len(arrows)==len(pairs) and all(type(x) is int and 0<=x<=2 for x in arrows)
        model=sum(lookup[t] for i,t in enumerate(triples) if mask>>i&1)
        for (i,j),a in zip(pairs,arrows):
            if a:model|=lookup[(i,i,j) if a==1 else (i,j,j)]
        assert model not in seen and all((model&f)!=f for f in forbidden)
        seen[model]=True
        tensor=[(i,j,k,-4 if model&lookup.get(tuple(sorted((i,j,k))),0) else 5)
                for i,j,k in itertools.product(range(n),repeat=3)]
        initial=tuple(tuple(int(i<=j) for i in range(n)) for j in range(n))
        work=[(tree,initial,0)]
        while work:
            branch,r,level=work.pop();nodes+=1;depth=max(depth,level)
            if branch==0:
                leaves+=1
                for a,b,c in itertools.combinations_with_replacement(range(n),3):
                    g=sum(t*r[a][i]*r[b][j]*r[c][k] for i,j,k,t in tensor)
                    assert g>=0
                continue
            i,j,mode,left,right=branch;assert i!=j and 0<=i<n and 0<=j<n and mode in (0,1)
            a=sum(r[j]) if mode else 1;b=sum(r[i]) if mode else 1
            u=tuple(a*x+b*y for x,y in zip(r[i],r[j]));factor=math.gcd(*u)
            assert a>0 and b>0 and factor>0
            new=tuple(x//factor for x in u)
            for side,k in [(left,i),(right,j)]:
                rays=list(r);rays[k]=new;work.append((side,tuple(rays),level+1))
    active=len(words);maxima=list(seen)
    # Cover all legal directed-loop and ordinary-triple subsets, including
    # nonmaximal ones that the search program did not explicitly output.
    covered=set();stack=maxima.copy()
    while stack:
        model=stack.pop()
        if model in covered:continue
        covered.add(model)
        for k in range(active):
            if model>>k&1:stack.append(model^(1<<k))
    legal={m for m in range(1<<active) if all(m&f!=f for f in forbidden)}
    assert covered==legal
    return {'colors':n,'template_words':active,'raw_models':1<<active,'forbidden_color_profiles':len(forbidden),
            'legal_models':len(legal),'certificate_models':len(seen),'cone_nodes':nodes,'leaves':leaves,
            'maximum_depth':depth,'packet_sha256':hashlib.sha256(raw).hexdigest()}
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('input',type=Path);args=ap.parse_args()
    print(json.dumps(verify(args.input)))
