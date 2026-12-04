"""Explicit local Kummer images for elliptic curves with three distinct rational two-torsion roots."""
from fractions import Fraction
from pathlib import Path
from math import isqrt
from sympy import factorint
import json, sys

def insert(piv,v):
    while v:
        p=v.bit_length()-1
        if p not in piv:
            piv[p]=v;return True
        v^=piv[p]
    return False

def ker(eqs,n):
    piv={}
    for row in eqs:insert(piv,row)
    sols=[]
    for j in range(n):
        if j in piv:continue
        w=1<<j
        for i,row in sorted(piv.items()):
            if (row&w).bit_count()%2:w|=1<<i
        sols.append(w)
    assert all(not ((v&r).bit_count()%2) for v in sols for r in eqs)
    return sols

def local_class(x,p):
    x=Fraction(x);assert x
    if p==-1:return int(x<0)
    n,d=x.numerator,x.denominator;v=0
    while n%p==0:n//=p;v+=1
    while d%p==0:d//=p;v-=1
    if p==2:u=(n*pow(d,-1,8))%8;return (v&1)+2*({1:0,3:1,5:2,7:3}[u])
    u=(n*pow(d,-1,p))%p;return (v&1)+2*int(pow(u,(p-1)//2,p)!=1)

def components(x,es):
    if x is None:return (1,1,1)
    ds=[x-e for e in es]
    if 0 in ds:
        i=ds.index(0);ds[i]=ds[(i+1)%3]*ds[(i+2)%3]
    return ds

def locrow(ds,p,bits):
    return local_class(ds[0],p)|(local_class(ds[1],p)<<bits)

def genlocal(p,es,known):
    width=1 if p==-1 else 3 if p==2 else 2
    target=1 if p==-1 else 3 if p==2 else 2
    piv={};cert=[]
    def use(x,source):
        ds=components(x,es);cs=[local_class(y,p) for y in ds]
        if cs[0]^cs[1]^cs[2]:return
        v=cs[0]|(cs[1]<<width)
        if insert(piv,v):cert.append({'x':str(x),'kind':source,'local_classes':cs,'vector':v})
    for x in es:use(x,'two-torsion')
    for x in known:use(x,'known rational point')
    if len(piv)<target:
        if p==-1:use(Fraction(es[1]+es[2],2),'sample')
        else:
            for depth in range(-3,12):
                scale=Fraction(p**max(depth,0),p**max(-depth,0))
                for a in range(1,100):
                    if a%p:
                        for e in es:use(e+scale*a,'sample')
                        if len(piv)==target:break
                if len(piv)==target:break
    assert len(piv)==target,(p,target,piv)
    return width,list(piv.values()),cert

def globalvec(x,es,primes):
    ds=components(x,es);K=len(primes);r=0
    for j,t in enumerate(ds[:2]):
        t=Fraction(t);n=t.numerator*t.denominator
        if n<0:r|=1<<(j*K);n=-n
        for i,p in enumerate(primes[1:],1):
            e=0
            while n%p==0:n//=p;e+=1
            if e%2:r|=1<<(j*K+i)
        assert isqrt(n)**2==n
    return r

def conduct(a,b,c,xs,known_primes=None):
    es=[-a*b,-a*c,-b*c];scale=a*b*c
    for x in xs:
        z=(1+a*x)*(1+b*x)*(1+c*x);assert isqrt(z)**2==z
    Xs=[x*scale for x in xs];P={2}
    for i in range(3):
        for j in range(i):
            diff=abs(es[i]-es[j])
            if known_primes is None:P.update(int(p) for p in factorint(diff))
            else:
                for p in known_primes:
                    if diff%p==0:
                        P.add(p)
                        while diff%p==0:diff//=p
                assert diff==1
    primes=[-1]+sorted(P);w=len(primes);eqs=[];cert=[]
    for p in primes:
        bits,basis,loc=genlocal(p,es,Xs)
        vals=[local_class(z,p) for z in primes]
        aug=vals+[v<<bits for v in vals]
        for h in ker(basis,2*bits):
            eqs.append(sum(1<<i for i,v in enumerate(aug) if (h&v).bit_count()%2))
        cert.append({'place':p,'width':bits,'image_basis':loc,'cumulative_dimension':len(ker(eqs,2*w))})
    space=ker(eqs,2*w);known={};generators=[]
    for x in es+Xs:
        v=globalvec(x,es,primes)
        if insert(known,v):generators.append({'X':str(x),'vector':v})
    assert all((v&r).bit_count()%2==0 for v in known.values() for r in eqs)
    extra=[];span=known.copy()
    for s in space:
        if insert(span,s):extra.append(s)
    def decode(V):
        ds=[1,1]
        for j in range(2):
            for i,t in enumerate(primes):
                if V>>(j*w+i)&1:ds[j]*=t
        return ds
    return {'abc':[a,b,c],'roots':es,'candidate_primes':primes,'local_images':cert,'linear_constraints':eqs,'global_selmer_dimension':len(space),'known_dimension':len(known),'known_generators':generators,'global_basis':space,'extra_mod_known':[{'vector':s,'squareclasses':decode(s)} for s in extra],'rank_lower_bound':len(known)-2,'rank_upper_bound':len(space)-2}
if __name__=='__main__':
    a,b,c=1,119191,1183924204;xs=[0,9932,18704,39729,189881,222743219182025507229956]
    out=conduct(a,b,c,xs);Path(__file__).with_name('complete-local-descent.json').write_text(json.dumps(out,indent=2)+'\n')
    print('primes',out['candidate_primes'],'Selmer',out['global_selmer_dimension'],'known',out['known_dimension'],'rank',out['rank_lower_bound'],out['rank_upper_bound'],'extra',out['extra_mod_known'])
