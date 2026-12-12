from itertools import product
from collections import Counter
from math import gcd,prod
import json

def mul(z,w):
    a,b=z;c,d=w
    return a*c-b*d,a*d+b*c

def conj(z):return z[0],-z[1]
def norm(z):return z[0]**2+z[1]**2
def div(z,w):
    a,b=mul(z,conj(w));n=norm(w)
    assert a%n==b%n==0
    return a//n,b//n

def powz(z,n):
    a=(1,0)
    for _ in range(n):a=mul(a,z)
    return a

def gprod(zs):
    a=(1,0)
    for z in zs:a=mul(a,z)
    return a

def stats(base,fs):
    P=[(mul(a,gprod([conj(f) if b else f for f,b in zip(fs,w)])),i,w) for i,a in enumerate(base) for w in product((0,1),repeat=len(fs))]
    assert len({z for z,_,_ in P})==len(P)
    assert not {z for z,_,_ in P}&{(-x,-y) for (x,y),_,_ in P}
    K=set();g=0;pin=Counter();fmax=0;cross=0;ideal=0
    for x,i,v in P:
        seen={};hist=Counter()
        for y,j,w in P:
            d=norm((x[0]+y[0],x[1]+y[1]));assert d>0
            hist[d]+=1;K.add(d);g=gcd(g,d)
            for f,l,r in zip(fs,v,w):assert (d%norm(f)==0)==(l==r)
            if d in seen:
                j0,w0=seen[d];assert w0==w
                if v!=w:
                    cross+=1
                    for f,l,r in zip(fs,v,w):
                        if l!=r:
                            dz=(base[j][0]-base[j0][0],base[j][1]-base[j0][1])
                            div(dz,conj(f) if l else f);ideal+=1
            else:seen[d]=j,w
            if i==0 and not any(v) and all(w) and j!=0:pin[d]+=1
        fmax=max(fmax,max(hist.values()))
    return dict(n=len(P),K=len(K),gcd=str(g),radius2=str(max(norm(z) for z,_,_ in P)),maxfiber=fmax,designated=len(pin),designated_max=max(pin.values()),off_tail_duplicate_edges=cross,ideal_checks=ideal)

def main():
    rows=[]
    for fs in [((1,2),),((1,2),(1,10)),((2,3),(15,28)),((1,2),(1,10),(3,100))]:
        T=gprod(fs);Q=norm(T);w0=2*T[0];v=(1,Q*Q)
        assert gcd(w0,Q)==1
        for r in (2,4,8,16):
            base=[(1,0)]
            for j in range(r+1):
                g=mul(powz(v,j),powz(conj(v),r-j));w=(w0*g[0],w0*g[1]);b=div((w[0]-T[0],w[1]-T[1]),conj(T))
                assert b[0]%Q==1 and b[1]%Q==0
                base.append(b)
            ctrl=[conj(b) if j%2 else b for j,b in enumerate(base)]
            a=stats(base,fs);b=stats(ctrl,fs)
            assert a['designated']==1 and a['designated_max']==r+1
            assert a['radius2']==b['radius2']
            rows.append(dict(primes=[norm(f) for f in fs],r=r,constructed=a,control=b,subperiod=int(a['radius2'])<Q*Q))
    return dict(rows=rows,complete_edges=sum(2*x['constructed']['n']**2 for x in rows),ideal_checks=sum(x['constructed']['ideal_checks']+x['control']['ideal_checks'] for x in rows))

if __name__=='__main__':print(json.dumps(main(),indent=2))
