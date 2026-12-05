"""Recover all equality cones from the certified nonnegative cubic expansions."""
import argparse,collections,gzip,itertools,json,math
from fractions import Fraction
from pathlib import Path
from emit_lean import base_rays,model,words

def equality(arcs,mask,root):
    m=model(arcs,mask)
    def score(i,j,k):
        t=tuple(sorted((i,j,k)))
        return -4 if t in words and m>>words.index(t)&1 else 5
    table=[(i,j,k,score(i,j,k)) for i,j,k in itertools.product(range(4),repeat=3)]
    regions=set();work=[(root,tuple(base_rays))]
    while work:
        node,r=work.pop()
        if node:
            i,j,flag,left,right=node;a=sum(r[j]) if flag else 1;b=sum(r[i]) if flag else 1
            new=tuple(a*x+b*y for x,y in zip(r[i],r[j]));d=math.gcd(*new);new=tuple(x//d for x in new)
            for which,child in ((i,left),(j,right)):
                rays=list(r);rays[which]=new;work.append((child,tuple(rays)))
            continue
        @__import__('functools').lru_cache(None)
        def coef(i,j,k):
            return sum(t*r[i][a]*r[j][b]*r[k][c] for a,b,c,t in table)
        zero=[i for i in range(4) if coef(i,i,i)==0]
        faces=[]
        for k in range(len(zero),0,-1):
            for face in itertools.combinations(zero,k):
                if any(set(face)<=old for old in faces):continue
                if all(coef(*t)==0 for t in itertools.combinations_with_replacement(face,3)):
                    faces.append(set(face));regions.add(tuple(sorted(r[i] for i in face)))
    return m,regions

def cyclic_refinements(mask):
    out=[]
    for color in itertools.product(range(3),repeat=4):
        if len(set(color))<3:continue
        def accept(t):
            c=sorted(color[i] for i in t)
            if len(set(c))==3:return True
            if len(set(c))==1:return False
            rep=c[1];single=c[0] if c[1]==c[2] else c[2]
            return (rep+1)%3==single
        complete=sum(1<<i for i,t in enumerate(words) if accept(t))
        if complete==mask:out.append(color)
    return out

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('packet',type=Path);parser.add_argument('out',type=Path);a=parser.parse_args()
    raw=json.loads(gzip.decompress(a.packet.read_bytes()));dims=collections.Counter();sources=collections.Counter();exceptional=[];data=[]
    for arcs,mask,tree in raw['rows']:
        full,regions=equality(arcs,mask,tree)
        if not regions:continue
        data.append([full,sorted(regions)])
        full_support=[reg for reg in regions if any(v[3]>0 for v in reg)]
        for reg in full_support:dims[len(reg)]+=1
        if full_support:
            opts=cyclic_refinements(full)
            def balanced(g,r):return all(len({sum(v[i] for i in range(4) if g[i]==j) for j in range(3)})==1 for v in r)
            for reg in full_support:
                if not any(balanced(g,reg) for g in opts):exceptional.append([full,reg])
            sources['four_positive_colors']+=1
        else:sources['boundary_only']+=1
    ans={'models':dict(sources),'full_weight_cones_by_dimension':dict(dims),'unexplained_full_cones':exceptional,
         'equalities':data}
    a.out.write_bytes(gzip.compress(json.dumps(ans,separators=(',',':')).encode(),mtime=0))
    print(json.dumps({k:(v if k!='equalities' else len(v)) for k,v in ans.items()}))
