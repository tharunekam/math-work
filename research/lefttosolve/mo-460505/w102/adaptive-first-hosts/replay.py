"""Rebuild a one-host table and check its explicit intersection deductions."""
from hashlib import sha1
from itertools import combinations
import json
from pathlib import Path


def demand(ok,msg):
    if not ok:
        raise ValueError(msg)


def add(x,y):
    result=0
    for p in (1,3,9,27,81,243,729):
        result+=p*((x+y)%3)
        x,y=x//3,y//3
    return result


def neg(x):
    return add(x,x)


def sub(x,y):
    return add(x,neg(y))


def rep(x):
    return min(x,neg(x))


def line(x,y):
    return {rep(t) for t in (x,y,add(x,y),sub(x,y))}


def encode(v):
    demand(len(v)==7 and all(type(x) is int and 0<=x<3 for x in v),'Invalid vector')
    return sum(d*3**i for i,d in enumerate(reversed(v)))


def source_table(inputs):
    def pinned(name,blob):
        data=(inputs/name).read_bytes()
        demand(sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==blob,'Changed '+name)
        return data
    catalogue=json.loads(pinned('rigid-bose-screen.json','5ef40b2fcd50d12856f7ec68df99b7134bb1e2ce'))['survivors'][227]
    factors=pinned('k10-factorizations.txt','f9b1dadfe373c8fd647d8b585bf8b5641dfd642f').decode().splitlines()
    inf=catalogue['infinity']; labels=[i for i in range(10) if i!=inf]
    triples=[]
    for matching in factors[catalogue['factorization']].split():
        pairs=[(int(matching[i]),int(matching[i+1])) for i in range(0,len(matching),2)]
        c,=[b if a==inf else a for a,b in pairs if inf in (a,b)]
        triples.extend([labels.index(a),labels.index(b),labels.index(c)] for a,b in pairs if inf not in (a,b))
    demand(triples==catalogue['specification'],'Incorrect factorization')
    D={1:0,neg(1):0}; orbits=[]
    for a,b,c in triples:
        pts=[encode(catalogue['rows'][i]+[(catalogue['phases'][i]+s)%3]) for i,s in ((a,0),(b,0),(c,1))]
        t=add(pts[0],add(pts[1],pts[2]))
        dirs={rep(sub(x,y)) for x,y in combinations(pts,2)}
        for d in dirs:
            for e in (d,neg(d)):
                demand(D.setdefault(e,t)==t,'Conflicting prescribed difference')
        orbits.append((dirs|{rep(t)},rep(t)))
    return D,orbits[0]


def assigned_table(base,orbit,host):
    D=dict(base)
    demand(host['orbit']==0 and len(host['signs'])==2 and all(s in (0,1) for s in host['signs']),'Wrong host')
    G,h=orbit; a,v=(encode(host[key]) for key in ('vertex_a','vertex_v'))
    demand(a==rep(a) and v==rep(v) and a not in G and v in G-{h},'Wrong host vertices')
    H=G|{a}|set().union(*(line(a,g) for g in G))
    A,V=line(h,a),line(v,a)
    short=H-(G|A|V)
    demand(len(H)==13 and len(short)==4,'Malformed host subspace')
    for ds,t in ((A-{a},neg(a) if host['signs'][0] else a),(V-{v},neg(v) if host['signs'][1] else v),(short,0)):
        for d in ds:
            for e in (d,neg(d)):
                demand(D.setdefault(e,t)==t,'Conflicting host assignments')
    return D


def replay(D, proof):
    D=dict(D)
    def nonlinear(seed):
        demand(len(seed)==len(set(seed))==3 and all(type(x) is int and 0<=x<2187 for x in seed),'Invalid seed')
        a,b,c=seed; t=add(a,add(b,c))
        return any(d in D and D[d]!=t for d in (sub(a,b),sub(a,c),sub(b,c)))
    def closure(seed):
        pts=list(dict.fromkeys(seed)); covered=set(pts)
        for i,x in enumerate(pts):
            if len(pts)>=28:break
            for y in pts[:i]:
                d=sub(x,y)
                if d not in D:continue
                z=sub(D[d],add(x,y))
                if z not in covered:
                    covered.add(z);pts.append(z)
                    if len(pts)>=28:break
        return covered
    def witness(w,amount):
        A,B=w['first'],w['second']
        demand(nonlinear(A) and nonlinear(B),'Each generating seed must be provably noncollinear')
        shared=w['shared']
        demand(len(shared)==len(set(shared))==amount,'Improper intersection witness')
        X,Y=closure(A),closure(B)
        demand(set(shared)<=X&Y,'The shared points were not generated')
        demand(len(closure(sorted(X|Y)))>=28,'The joint forced hull does not exceed 27')
        if amount==4:return None
        a,b,c=shared;t=add(a,add(b,c))
        return {d:t for x,y in combinations(shared,2) for d in (sub(x,y),sub(y,x))}
    for round_ in proof['rounds']:
        proposals={}
        for w in round_:
            for d,t in witness(w,3).items():
                demand(proposals.setdefault(d,t)==t and D.get(d,t)==t,'Conflicting intermediate inference')
        demand(any(d not in D for d in proposals),'Empty deduction round')
        D.update(proposals)
    end=proof['terminal'];kind=end['type']
    if kind=='four-shared':
        witness(end['witness'],4)
    elif kind=='inconsistent-defect':
        p,q=[witness(w,3) for w in end['certificates']];d=end['direction']
        demand(d in p and d in q and p[d]!=q[d],'No contradictory inferred sums')
    elif kind=='known-conflict':
        p=witness(end['witness'],3);d=end['direction']
        demand(d in D and d in p and D[d]!=p[d],'No contradiction with prescribed sums')
    elif kind=='closed-nine':
        u,v=end['basis']
        demand(all(type(x) is int and 0<x<2187 for x in (u,v)),'Invalid basis')
        W={add(a,b) for a in (0,u,neg(u)) for b in (0,v,neg(v))}
        demand(len(W)==9 and set(end['triangle'])<=W and nonlinear(end['triangle']),'Missing proper triangle')
        for x,y in combinations(W,2):
            d=sub(x,y)
            demand(d in D and sub(D[d],add(x,y)) in W,'Two-space is not closed')
    else:
        raise ValueError('Unrecognized terminal obstruction '+str(kind))
    return kind
