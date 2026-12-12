import itertools as it
import json
import math
from collections import Counter
from functools import reduce

F = (((1,2),(2,3)),((1,10),(15,28)),((3,100),(215,232)))
S = ((9,1,8,10),(7063,16533,1,4509),(1001390441,1,224243188,112121594))
PAIRS = ((2,3),(1,3),(2,3))
TAIL = ((4,1),(10,3),(20,1),(100000,11))

def product(seq):
    x,y=1,0
    for u,v in seq:
        x,y=x*u-y*v,x*v+y*u
    return x,y

def norm(z):
    return sum(x*x for x in z)

def words(h,k,control):
    for w in it.product(range(4),repeat=h):
        s=1
        fs=[]
        for b,j in enumerate(w):
            weights=list(S[b]); i,l=PAIRS[b]
            if control: weights[i],weights[l]=weights[l],weights[i]
            s*=weights[j]
            for r,(x,y) in enumerate(F[b]):
                fs.append((x,-y if j&(1<<r) else y))
        for v in it.product((0,1),repeat=k):
            a,b=product(fs+[(x,(-1)**j*y) for j,(x,y) in zip(v,TAIL)])
            yield (s*a,s*b),v

def audit(P,tail):
    ns=[norm(z) for z,_ in P]
    assert len({z for z,_ in P})==len(P)
    assert not {z for z,_ in P}&{(-x,-y) for (x,y),_ in P}
    labels=set();g=0;pins=[];maxfiber=0;coll=0;off=0
    for i,((x,y),v) in enumerate(P):
        hist=Counter(); seen=set()
        for j,((a,b),w) in enumerate(P):
            d=ns[i]+ns[j]+2*(x*a+y*b)
            assert d>0
            hist[d]+=1
            if v!=w:
                assert d not in seen
                seen.add(d);off+=1
            for q,l,r in zip(tail,v,w):
                assert (d%norm(q)==0)==(l==r)
        labels.update(hist);g=math.gcd(g,*hist);pins.append(len(hist))
        maxfiber=max(maxfiber,max(hist.values()))
        coll+=sum(c*(c-1)//2 for c in hist.values())
    return dict(K=len(labels),gcd=str(g),radius2=str(max(ns)),pinMin=min(pins),pinMax=max(pins),fmax=maxfiber,pincoll=sum(p<len(P) for p in pins),coll=coll),off

def main():
    rows=[]
    total_off=0
    for h in range(1,4):
        for k in range(5):
            a,oa=audit(list(words(h,k,False)),TAIL[:k]);b,ob=audit(list(words(h,k,True)),TAIL[:k]);total_off+=oa+ob
            q=math.prod(norm(z) for block in F[:h] for z in block)*math.prod(norm(z) for z in TAIL[:k])
            rows.append(dict(h=h,k=k,n=4**h*2**k,constructed=a,control=b,subperiod=int(a['radius2'])<q*q,off_tail_injection_checks=oa+ob))
    old=[]
    fs=sum(F,())
    for g in range(2,7):
        for e in (1,2):
            points=[];controls=[]
            scalars=[13,3,1,9] if e==1 else [845,604,1,906]
            for w in range(2**g):
                z=product([(x,-y if w&(1<<j) else y) for j,(x,y) in enumerate(fs[:g]) for _ in range(e)])
                s=scalars[w] if w<4 else 1
                t=scalars[{1:3,3:1}.get(w,w)] if w<4 else 1
                points.append(((s*z[0],s*z[1]),()))
                controls.append(((t*z[0],t*z[1]),()))
            a,_=audit(points,());b,_=audit(controls,())
            old.append(dict(g=g,e=e,n=2**g,constructed=a,control=b))
    return dict(rows=rows,old_interpolation=old,total_off_tail_checks=total_off,complete_edges=sum(2*r['n']**2 for r in rows+old))

if __name__=='__main__':
    print(json.dumps(main(),indent=2))
