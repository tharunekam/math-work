"""Exact subgroup membership by recursive descent, with a returned word or obstruction depth."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt
from pathlib import Path
import json,sys
from verify_thirds import parameters,seeds,add,neg,mul,formal_sum

def half(P,e,A,B):
    if P is None:return None
    X,Y=P;rs=[]
    for z in e:
        q=X-z
        if q<0:return False
        a,b=isqrt(q.numerator),isqrt(q.denominator)
        if a*a!=q.numerator or b*b!=q.denominator:return False
        rs.append(Q(a,b))
    u,v,w=rs
    if u*v*w!=-Y:w=-w
    t=u*v+v*w+w*u;H=(X+t,-Y-(u+v+w)*t)
    assert add(H,H,A,B)==P
    return H

def decide(abc,basis,tor,reps,H,R=3,depth=3):
    e,A,B=parameters(abc);n=len(basis)
    lookup={};zero=(0,)*n
    def store(P,w,T):
        lookup[P]=(w,T);lookup[neg(P)]=(tuple(-x for x in w),neg(T))
    def gen(i,left,w,S):
        if i==n:
            for T in tor:store(add(S,T,A,B),tuple(w),T)
            return
        for k in range(-left,left+1):gen(i+1,left-abs(k),w+[k],add(S,mul(k,basis[i],A,B),A,B))
    gen(0,R,[],None)
    combos=[]
    for mask in range(1<<n):
        w=tuple(mask>>i&1 for i in range(n));S=formal_sum(w,basis,A,B)
        for j in reps:combos.append((w,tor[j],add(S,tor[j],A,B)))
    cache={}
    def rec(P,k):
        if P in lookup:return 'inside',lookup[P]
        key=(P,k)
        if key in cache:return cache[key]
        if not k:return 'unresolved',None
        uncertain=False
        for w,T,S in combos:
            U=half(add(P,neg(S),A,B),e,A,B)
            if U is False:continue
            state,val=rec(U,k-1)
            if state=='inside':
                W,V=val;out=(tuple(a+2*b for a,b in zip(w,W)),add(T,add(V,V,A,B),A,B))
                assert add(formal_sum(out[0],basis,A,B),out[1],A,B)==P
                cache[key]=('inside',out);return cache[key]
            if state=='unresolved':uncertain=True
        cache[key]=('unresolved' if uncertain else 'outside',None)
        return cache[key]
    for k in range(1,depth+1):
        answer,cert=rec(H,k)
        if answer!='unresolved':
            if cert:cert=[list(cert[0]),None if cert[1] is None else list(map(str,cert[1]))]
            return dict(status=answer,depth=k,word=cert)
    return dict(status='unresolved',depth=depth)

def main():
    src,raw,out=sys.argv[1:4];groups=seeds(src,True);rows={tuple(r[0]):r for r in map(json.loads,open(raw))};results=[]
    for abc,basis in groups.items():
        r=rows[abc];tor=[tuple(map(Q,T)) if T else None for T in r[1]]
        for mask,i,h,word,j in r[3]:
            if word is not None:continue
            v=decide(abc,basis,tor,r[2],tuple(map(Q,h)))
            print(abc,mask,v,flush=True);results.append(dict(abc=abc,mask=mask,torsion_index=i,half=h,**v))
    Path(out).write_text(json.dumps(results,indent=2)+'\n')
if __name__=='__main__':main()
