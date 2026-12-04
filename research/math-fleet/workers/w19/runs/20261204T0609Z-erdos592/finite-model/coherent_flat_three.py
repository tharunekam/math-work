"""At most126 finite signatures for unequal X profiles and a common flat Y.

All constructors write explicit words. There is no target schedule search.
"""
from collections import defaultdict
from random import Random
from coherent_flat_one import signature, coherent_schedule as flat_one_schedule
from gluing import verify_profiles


def middle_word(xab, xac, xbc, h, q):
    abn, acn, bcn = map(len, (xab, xac, xbc))
    w = []
    for i in range(q):
        w.extend(((0,1,0 if i==0 else xab[i-1]),(1,1,0 if i==0 else h)))
    w.append((0,3,0 if q==0 else xab[q-1]))
    if q < abn-1:
        w.append((1,3,0 if q==0 else h))
        for j in range(acn):
            w.append((2,3 if j==acn-1 else 1,0 if j==0 else h))
            w.append((0,3 if j==acn-1 else 2,xac[j]))
        for j in range(1,bcn+1):
            w.append((1,2,xbc[j-1]))
            if j<bcn:
                w.append((2,2,h))
        for j in range(q+1,abn):
            w.extend(((1,1,h),(0,1,xab[j])))
    else:
        assert q>0
        w.append((1,2,h))
        for j in range(bcn):
            w.append((2,3 if j==bcn-1 else 2,0 if j==0 else h))
            w.append((1,3 if j==bcn-1 else 2,xbc[j]))
        for j in range(1,acn+1):
            w.append((0,3 if j==acn else 2,xac[j-1]))
            if j<acn:
                w.append((2,1,h))
    return tuple(w)


def tail_word(xab, xac, xbc, h, q, p):
    abn, acn, bcn = map(len, (xab, xac, xbc))
    w=[(0,3,0)]
    for j in range(p+1):
        w.append((1,2,0 if j==0 else xbc[j-1]))
        w.append((2,3 if j==p else 2,0 if j==0 else h))
    w.append((1,3 if q==0 else 1,xbc[p]))
    for i in range(1,q+1):
        w.append((0,3 if i==q else 1,xab[i-1]))
        w.append((1,3 if i==q else 1,h))
    if q==0:
        for j in range(1,acn+1):
            w.append((0,3 if j==acn else 2,xac[j-1]))
            if j<acn:
                w.append((2,1,h))
    else:
        for j in range(1,acn):
            w.append((2,1,h))
            w.append((0,3 if j==acn-1 else 2,xac[j]))
    for j in range(p+1,bcn):
        w.extend(((2,2,h),(1,2,xbc[j])))
    for j in range(q+1,abn):
        w.extend(((1,1,h),(0,1,xab[j])))
    return tuple(w)


def prefix_word(xab, xac, xbc, h, q, p):
    abn, acn, bcn = map(len, (xab, xac, xbc))
    assert p>=1 and q>=1
    w=[]
    for i in range(q):
        w.extend(((0,1,0 if i==0 else xab[i-1]),(1,1,0 if i==0 else h)))
    w.append((0,3,xab[q-1]))
    w.append((1,2,h))
    for j in range(p):
        w.append((2,2,0 if j==0 else h))
        w.append((1,3 if j==p-1 else 2,xbc[j]))
    w.append((2,1,h))
    if q==abn-1:
        for j in range(1,acn+1):
            w.append((0,3 if j==acn else 2,xac[j-1]))
            if j<acn:
                w.append((2,3 if j==acn-1 else 1,h))
    else:
        for j in range(1,acn):
            w.append((0,3 if j==acn-1 else 2,xac[j-1]))
            w.append((2,3 if j==acn-1 else 1,h))
        for i in range(q+1,abn):
            w.append((1,1,h))
            w.append((0,3 if i==abn-1 else 1,xab[i]))
    for j in range(p+1,bcn+1):
        w.append((1,2,xbc[j-1]))
        if j<bcn:
            w.append((2,2,h))
    return tuple(w)


def five_word(xab, xac, xbc, h, a, q, s, p, t):
    abn, acn, bcn = map(len, (xab, xac, xbc))
    assert 1<=a and a+1<s<abn and 2<=q<acn and 0<=p<t<bcn
    assert max(xab[:a])==xac[0] and max(xac[1:q])==xab[a]
    assert max(xab[a+1:s])==xac[q] and max(xac[q+1:])==xab[s]
    assert h<=xbc[p] and xbc[t]==h and max(xbc[p+1:])<=h
    w=[(0,3,0)]
    for j in range(p+1):
        w.append((1,2,0 if j==0 else xbc[j-1]))
        w.append((2,3 if j==p else 2,0 if j==0 else h))
    w.append((1,1,xbc[p]))
    for i in range(1,a+1):
        w.append((0,3 if i==a else 1,xab[i-1]))
        w.append((1,3 if i==a else 1,h))
    for j in range(1,q):
        w.append((2,1,h))
        w.append((0,3 if j==q-1 else 2,xac[j]))
    for j in range(p+1,t):
        w.extend(((2,2,h),(1,2,xbc[j])))
    w.extend(((2,3,h),(1,1,h)))
    for i in range(a+1,s):
        w.append((0,3 if i==s-1 else 1,xab[i]))
        w.append((1,3 if i==s-1 else 1,h))
    for j in range(q+1,acn):
        w.append((2,1,h))
        w.append((0,3 if j==acn-1 else 2,xac[j]))
    for j in range(t+1,bcn):
        w.extend(((2,2,h),(1,2,xbc[j])))
    for j in range(s+1,abn):
        w.extend(((1,1,h),(0,1,xab[j])))
    return tuple(w)


def coherent_schedule(xab, xac, xbc, h):
    xab, xac, xbc=map(tuple,(xab,xac,xbc))
    assert h in (1,2,3)
    sig=signature(xab)
    assert signature(xac)==sig==signature(xbc)
    top,first,last,before,after,multiple=sig
    if len(xab)==1:
        assert len(xac)==len(xbc)==1
        w,_=flat_one_schedule(xab,xac,xbc)
        branch='single-gap profiles'
    elif top<=h:
        w=middle_word(xab,xac,xbc,h,xab.index(top))
        branch='unequal-length Middle-Nest'
    elif h==1:
        w,sub=flat_one_schedule(xab,xac,xbc)
        branch='height one: '+sub
    else:
        assert h==2 and top==3
        if before<=first:
            q=xab.index(3)
            p=max(i for i,v in enumerate(xbc) if v==3)
            w=tail_word(xab,xac,xbc,h,q,p)
            branch='unequal-length finish-tail'
        elif after<=last:
            q=max(i for i,v in enumerate(xab) if v==3)
            p=xbc.index(3)
            w=prefix_word(xab,xac,xbc,h,q,p)
            branch='unequal-length finish-prefix'
        else:
            assert first==last==1 and before==after==2
            a=xab.index(2)
            q=xac.index(3)
            r=max(xac[q+1:])
            if r==3:
                assert multiple
                s=max(i for i,v in enumerate(xab) if v==3)
            else:
                assert r==2 and not multiple
                last_three=max(i for i,v in enumerate(xab) if v==3)
                s=max(i for i in range(last_three+1,len(xab)) if xab[i]==2)
            p=max(i for i,v in enumerate(xbc) if v==3)
            t=max(i for i,v in enumerate(xbc) if v==2)
            w=five_word(xab,xac,xbc,h,a,q,s,p,t)
            branch='height two: unequal-length five phases'
    profiles=tuple((x,(h,)*(len(x)-1)) for x in (xab,xac,xbc))
    verify_profiles(profiles,3,w)
    return w,branch


def self_check():
    rng=Random(5921905)
    groups=defaultdict(list)
    for _ in range(1000):
        x=tuple(rng.randint(1,3) for _ in range(rng.randint(1,80)))
        groups[signature(x)].append(x)
    fixtures=[
        ((1,1,1,1,1,2,3,2,1),(1,2,3,2,1),(1,2,1,3,2,1)),
        ((1,2,3,1,3,2,1),(1,2,1,3,2,3,2,1),(1,1,2,3,3,2,1)),
        ((1,2,3,2),(1,1,2,3,1,2),(1,2,1,3,2,2))]
    branches=defaultdict(int)
    checked=0
    unequal=0
    for xs in fixtures:
        for h in (1,2,3):
            _,branch=coherent_schedule(*xs,h)
            branches[branch]+=1
            checked+=1
    for words in groups.values():
        if len(words)<3:
            continue
        xs=rng.sample(words,3)
        for h in (1,2,3):
            _,branch=coherent_schedule(*xs,h)
            branches[branch]+=1
            checked+=1
            unequal+=len(set(map(len,xs)))>1
    return {'direct_certificates_verified':checked,
            'unequal_length_random_cases':unequal,
            'branches':dict(branches),'target_schedule_search_used':False}


if __name__=='__main__':
    import json
    print(json.dumps(self_check()))
