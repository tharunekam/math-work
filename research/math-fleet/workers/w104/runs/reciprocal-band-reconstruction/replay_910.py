"""Exact bands 9/10 replay, standard library only.
The finite audit is independently reproducible with direct modular inversion.
Python may take longer than the native 128-bit runs.
"""
from math import isqrt
import json
M=443520
PAIRS={"129":[[31,5],[151,15],[29191,105],[21169,252],[3301,330],[199,99],[6337,144],[769,192],[193,48],[10753,896]],"137":[[43,7],[14449,42],[71,35],[13,6],[1009,252],[449,112],[3169,792],[23,11],[15361,1920],[7681,1920]],"145":[[73,9],[127,7],[5419,21],[331,15],[3361,84],[641,32],[18433,1152],[353,44],[991,495],[577,72]],"153":[[31,5],[113,14],[61,30],[23041,240],[5281,1320],[4621,2310],[8581,330],[37,18],[7681,1920],[15361,1920]],"161":[[109,18],[19,9],[5347,99],[2113,22],[337,21],[3361,84],[449,112],[61,30],[15361,1920],[181,90],[7681,1920],[14081,3520]]}
PRIMES=[[241,241,24],[249,3,2],[257,257,16],[265,5,4],[273,3,2],[281,281,70],[297,11,10],[305,5,4],[313,313,156],[321,3,2]]
EXPECTED={(6,9):11,(6,10):17,(7,9):11,(7,10):5,(8,9):4,(8,10):12,(9,9):4,(9,10):2,(10,10):4,(11,9):2,(11,10):1,(14,10):1,(17,9):1}
def modular():
    out={}
    for key,ps in PAIRS.items():
        u=int(key); D=u*(9*u-1024); vals=list(range(M)); trace=[]
        for p,o in ps:
            assert M%o==0 and pow(4,o,p)==1
            sq={i*i%p for i in range(p)}
            good={j for j in range(o) if (D*pow(4,j,p)+u)%p in sq}
            vals=[j for j in vals if j%o in good]
            trace.append([p,o,len(vals)])
        assert vals==[M-5]
        out[key]={'D':D,'trace':trace,'js':vals}
    for u,p,o in PRIMES:
        assert all(p%d for d in range(2,isqrt(p)+1))
        assert u%p==0 and u%(p*p)!=0 and o%2==0 and pow(2,o,p)==1
        assert all(pow(2,i,p)!=1 for i in range(1,o))
    assert pow(4,29,233)==pow(4,29,59)==1
    assert [j for j in range(29) if (49*pow(4,j,233)+1)%233==0]==[9]
    assert (11417*pow(4,9,59)+233)%59==30
    assert 30 not in {i*i%59 for i in range(59)}
    assert 300377%11==0 and 329%11==10
    assert 10 not in {i*i%11 for i in range(11)}
    assert (331945+337)%3==2
    return out
def v2(x):
    assert x>0
    return (x&-x).bit_length()-1
def reconstruct(h,c):
    q=1<<h; S=q*q-q+1; R=q<<c; B=1<<c
    out=set();count=0
    urange=range(1,B//2+1,2) if h>=c+1 else range(-B+1,B,2)
    for m in range(-2*B+1,B,2):
        for u in urange:
            count+=1
            p=q*(u-m)-u; H=q*(2*u-m)-(u+m)
            if p<=0 or H<=0: continue
            D=H*H-R*p
            if D<0:continue
            z=isqrt(D)
            if z*z!=D:continue
            X,Y=H+z,H-z
            if Y<=0:continue
            l,k=v2(X),v2(Y)
            if not (2<=k<=2*h and 2<=l<=2*h and k+l==h+c):continue
            a,b=X>>l,Y>>k
            if a>=1<<k or b>=1<<l:continue
            s,t=a<<(2*h-k),b<<(2*h-l)
            if max(s,t)>=S:continue
            assert (2*(q+1)*s*t+s+t)%S==0
            out.add(tuple(sorted((s,t))))
    return out,count
def brute(h):
    q=1<<h;S=q*q-q+1;out={9:set(),10:set()};count=0
    for k in range(2,min(2*h,(h+10)//2)+1):
        for a in range(1,1<<k,2):
            count+=1
            s=a<<(2*h-k)
            if s>=S:continue
            try:t=(-s*pow(2*(q+1)*s+1,-1,S))%S
            except ValueError:continue
            assert t>0
            c=k+2*h-v2(t)-h
            if c in out:out[c].add(tuple(sorted((s,t))))
    return out,count
def main():
    profile={};ac=bc=0
    for h in range(6,38):
        b,n=brute(h);bc+=n
        for c in (9,10):
            a,n=reconstruct(h,c);ac+=n
            assert a==b[c] and len(a)==EXPECTED.get((h,c),0)
            profile[f'{h}/{c}']=sorted(a)
    assert ac==22806528 and bc==33553856
    print(json.dumps({'modular':modular(),'parameter_pairs':ac,'raw_numerators':bc,'finite':profile},indent=2))
if __name__=='__main__':main()
