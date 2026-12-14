"""Exact mixed-radix common-transversal construction, research only."""
import math,itertools,json
from experiment import H,add,sub,mul,conj,norm,digest

def residue(x,g):
    q=norm(g); a,b=mul(x,conj(g))
    return (a%q,b%q)
def reps(g):
    q=norm(g); m=sum(map(abs,g))+2
    out=[]
    for x in itertools.product(range(-m,m+1),repeat=2):
        a,b=mul(x,conj(g))
        if -q<=2*a<q and -q<=2*b<q:out.append(x)
    assert len(out)==q and len({residue(x,g) for x in out})==q
    return out

def seed(g):
    q=norm(g); h=conj(g)
    if q==7:return sorted(H)
    rows={}
    for a,b in itertools.product(reps(g),reps(h)):
        x=add(a,b);u,v=residue(x,g),residue(x,h)
        row=rows.setdefault(u,{})
        if v not in row or (norm(x),x)<(norm(row[v]),row[v]):row[v]=x
    match={}
    def aug(u,seen):
        for v,x in sorted(rows[u].items(),key=lambda z:(norm(z[1]),z[1],z[0])):
            if v in seen:continue
            seen.add(v)
            if v not in match or aug(match[v][0],seen):match[v]=(u,x);return True
        return False
    for u in sorted(rows):assert aug(u,set())
    T=sorted(x for u,x in match.values())
    assert len(T)==q==len({residue(x,g) for x in T})==len({residue(x,h) for x in T})
    assert max(map(norm,T))<=3*q
    return T

def build(gs):
    qs=list(map(norm,gs)); P=math.prod(qs); b=len(gs)
    assert all(math.gcd(qs[i],qs[j])==1 for i in range(b) for j in range(i))
    Ts=list(map(seed,gs));ws=[]
    for j in range(b):
        w=(1,0)
        for i,g in enumerate(gs):
            if i!=j:w=mul(w,g if i<j else conj(g))
        ws.append(w)
        assert norm(w)==P//qs[j]
    colors=[[],[]]
    for word in itertools.product(*[list(enumerate(T)) for T in Ts]):
        p=(sum(mul(w,x)[0] for w,(k,x) in zip(ws,word)),sum(mul(w,x)[1] for w,(k,x) in zip(ws,word)))
        colors[sum(k for k,x in word)%2].append(p)
    assert len(set(colors[0]+colors[1]))==P
    maxradius=max(norm(x) for x in colors[0]+colors[1]);assert maxradius<P*P
    colors[0].pop();A,B=colors;assert len(A)==len(B)==(P-1)//2
    labels={norm(sub(x,y)) for x in A for y in B}
    assert 0 not in labels
    return dict(gs=gs,qs=qs,n=len(A),K=len(labels),gcd=math.gcd(*labels),maxradius2=maxradius,edges=len(A)*len(B),hash=digest(labels),seeds=Ts,weights=ws)

if __name__=='__main__':
    gs=[[(3,1),(4,1)],[(3,1),(5,2)],[(3,1),(6,1)],[(3,1),(4,1),(5,2)],[(3,1),(4,1),(6,1)],[(3,1),mul((4,1),(5,2))]]
    print(json.dumps([build(g) for g in gs],separators=(',',':')))
