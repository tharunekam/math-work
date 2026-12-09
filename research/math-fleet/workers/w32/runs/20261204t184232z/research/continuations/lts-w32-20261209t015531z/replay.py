from math import gcd
from itertools import product
import json
P=[(5,2,1),(13,3,2),(17,4,1),(101,10,1),(109,10,3),(113,8,7)]
q=1
for p,_,_ in P:q*=p
W=[w for w in range(64) if (w&7).bit_count()%2==0 and (w>>3).bit_count()%2==0]
def mul(a,b):
    x,y=a;u,v=b
    return x*u-y*v,x*v+y*u
def norm(z):return sum(t*t for t in z)
def gen(w,slots):
    z=(1,0)
    for i in slots:
        _,x,y=P[i];z=mul(z,(x,-y if w>>i&1 else y))
    return z
def full(w,mode,c):
    if mode=='primitive':return []
    def rank(i):return (0 if w>>i&1==c else 10)+(i+(w>>3)+c)%3,i
    lo=sorted(range(3),key=rank);hi=sorted(range(3,6),key=rank)
    return [lo[0],hi[0]] if mode=='double' else lo[:2]+hi[:1]
def make(n,mode,c):
    out=[];seen=set()
    def add(w,F,h,anchor):
        factor=mul(gen(w,range(6)),gen(w^63,F));r=2
        while True:
            candidates=[]
            for u in product(range(-r,r+1),repeat=2):
                if norm(u)>r*r or sum(u)%2!=c or gcd(norm(u),q)!=1:continue
                z=mul(factor,u)
                if z not in seen:candidates.append(z)
            candidates.sort(key=lambda z:(norm(z),abs(z[1]),*z))
            if len(candidates)>=h:break
            r*=2
            assert r<=1024
        for z in candidates[:h]:
            assert z not in seen and norm(z)%q==0 and sum(z)%2==c
            assert set(F)=={i for i,(p,_,_) in enumerate(P) if all(x%p==0 for x in z)}
            seen.add(z);out.append((z,w,anchor))
    if c==0:
        m=n//4;add(0,[],m,True)
        for j,w in enumerate(W[1:],1):add(w,full(w,mode,c),(n-m)*j//15-(n-m)*(j-1)//15,False)
    else:
        for w in W:add(w,full(w,mode,c),n//16,False)
    assert len(out)==n
    return out
def run(n,mode):
    A,B=make(n,mode,0),make(n,mode,1)
    assert not ({a[0] for a in A}&{b[0] for b in B})
    K=set();cl={};assigned={};pinmin=n;maxfiber=0;ordered=0;g=0
    for a,_,anchor in A:
        counts={}
        for b,w,_ in B:
            k=(a[0]-b[0])**2+(a[1]-b[1])**2
            assert k>0 and any(k%p==0 for p,_,_ in P[:3]) and any(k%p==0 for p,_,_ in P[3:])
            g=gcd(g,k);K.add(k);counts[k]=counts.get(k,0)+1
            if anchor:
                e=q//gcd(k,q);cl.setdefault(e,set()).add(k);assigned.setdefault((e,k),set()).add(w)
        pinmin=min(pinmin,len(counts));maxfiber=max(maxfiber,max(counts.values()));ordered+=sum(v*(v-1) for v in counts.values())
    assert len(set.union(*cl.values()))==sum(map(len,cl.values()))
    return dict(n=n,mode=mode,K=len(K),gcd=str(g),T=str(max(norm(z) for z,_,_ in A+B)//q),minPin=pinmin,maxFiber=maxfiber,ordered=ordered,anchorPalette=sum(map(len,cl.values())),classes=len(cl),overlap=sum(len(w)>1 for w in assigned.values()))
if __name__=='__main__':
    print(json.dumps([run(n,mode) for n in (128,256,512) for mode in ('primitive','double','triple')],indent=2))
