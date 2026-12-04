"""Auxiliary rank and root checks for the 2+11 component partition."""
from thirteen_multi_algebra import *
from thirteen_tree_projection import trigpoly
import thirteen_path_three as pivots
import thirteen_path_projected as proj

def substitute(raw,pair):
    a,d=(2,0) if pair==(1,1) else (1,1)
    out={}
    for t,v in raw.items():
        c=Counter()
        for (i,j,h),coef in v.items():
            u,w=i+a*h,j+d*h
            if u<0 or (u==0 and w<0):u,w=-u,-w
            c[u,w]+=coef
        out[t]={j:y for j,y in c.items() if y}
    return out
def hall(ranks,raw):
    ids={}
    for j,g in raw.items():
        p=tuple(sorted(g.items()));lo,hi=ranks[j]
        if p in ids:
            a,b=ids[p];lo=max(a,lo);hi=min(b,hi)
        ids[p]=(lo,hi)
    eq=set()
    for a in range(1,9):
      for b in range(a,9):
        k=b-a+1
        s=sorted([p for p,(l,h) in ids.items() if a<=l and h<=b],key=lambda p:(len(p),p))
        for i in range(len(s)-k):
            r=set()
            for P,Q in combinations(s[i:i+k+1],2):
                L,H=ids[P];l,h=ids[Q]
                if max(l,L)>min(h,H):continue
                d=dict(P);g=dict(Q)
                p=tuple(sorted((j,d.get(j,0)-g.get(j,0)) for j in d.keys()|g.keys() if d.get(j,0)!=g.get(j,0)))
                assert p;r.add(p)
            eq.add(tuple(sorted(r)))
    return sorted(eq,key=lambda r:(len(r),sum(map(len,r)),r))
def run():
    pivots.trigpoly=trigpoly;proj.trigpoly=trigpoly;proj.possible=possible
    C=Counter()
    for J,K,b,r,size in rows():
        if size!=(2,11):continue
        n=len(set(b))-1
        raw=angular_coordinates(J,K,b);eqs=model(r,raw)
        if n==1:
            res=unary(eqs)
            if res:
                assert J==K==(0,1) and ''.join(map(str,b)) in ('0111100111110','0222200222220')
                C['constant-turn path']+=1
            else:C['unary projection']+=1
            continue
        if n==2:
            if not eqs:
                eqs=hall(r,raw)
                assert len(eqs)==51
                C['rank pigeonhole']+=1
            assert test(eqs)==[]
            C['binary projection']+=1
            continue
        A=graph(J,K)[3]
        pairs={tuple(sorted(b[j] for j in U)) for t,U in A if len(U)==2 and r[t]==(3,3)}
        if pairs:
            assert pairs in [{(1,1)},{(1,2)}]
            m=substitute(raw,next(iter(pairs)));eqs=model(r,m)
            resid=[] if eqs is None else test(eqs)
        else:
            _,row,branches=pivots.find(eqs)
            if set(branches)=={(x,3*y*z-1,z-y),(x,y*z-1,-y-z)}:pv=x
            else:
                assert set(branches)=={(z,3*y*y+1,-2*y),(z,y*y-1,-2*y)}
                pv=z
            resid=proj.check(pv,[v for v in eqs if v!=row])
        assert resid==[]
        C['angular sum' if pairs else 'rational pivot']+=1
    print(dict(C),flush=True)
    assert C=={'constant-turn path':2,'binary projection':72,'rank pigeonhole':1,'rational pivot':7,'unary projection':3,'angular sum':8}
if __name__=='__main__':run()
