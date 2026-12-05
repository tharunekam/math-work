"""Independently count the exact high-level steps of the rational-density header machine."""
from itertools import product
from random import Random
import hashlib
import json
from machine import operate


def header(word):
    seen=[]
    i=0
    while i+1<len(word) and word[i]:
        seen.append(bool(word[i+1]))
        i+=2
    if i==len(word):return seen,[],i+1
    if word[i]:return seen,[],i+3
    return seen,word[i+2:],i+2


def exact(p,q,word):
    ds,rest,first=header(word)
    _,body,second=header(rest)
    B,w=len(body),len(ds)
    x=sum(1<<i for i,b in enumerate(ds) if b)
    m=min(B,x);t=p*m//q
    start=first+second+B+w+2
    borrows=m+(x-m).bit_count()-x.bit_count()
    count=3*m+2*borrows+(w+2 if B>x else 1)
    halve=3*t-2*t.bit_count()+3*t.bit_length()+1
    residual=max(w,max(B-m-1,0))
    output=B+t.bit_length()+w+t+5+residual
    assert start<=2*len(word)+8 and count<=5*B+2*w+2
    assert halve<=6*t+1 and output<=3*len(word)+2*t+5
    return (start,count,halve,output)


def run():
    digest=hashlib.sha256()
    words=0;upperSlack=None;maxSteps=0
    def one(p,q,w):
        nonlocal words,upperSlack,maxSteps
        costs=exact(p,q,w)
        _,steps=operate(p,q,w)
        assert steps==sum(costs),(p,q,w,costs,steps)
        slack=(12+8*p)*len(w)+16-steps
        assert slack>=0
        upperSlack=slack if upperSlack is None else min(upperSlack,slack)
        maxSteps=max(maxSteps,steps);words+=1
        digest.update(json.dumps([p,q,list(w),costs],separators=(',',':')).encode()+b'\n')
    for length in range(13):
        for w in product([0,1],repeat=length):one(5,7,w)
    rng=Random(1052387)
    def frame(x,width):
        return [b for i in range(width) for b in (1,(x>>i)&1)]+[0,0]
    for _ in range(500):
        w=rng.randrange(1,17);x=rng.randrange(1<<w)
        B=rng.randrange(100);p=rng.randrange(24);q=rng.randrange(1,25)
        if p==0:p=1
        other=rng.randrange(32)
        one(p,q,frame(x,w)+frame(other,other.bit_length())+[rng.randrange(2) for _ in range(B)])
    return {'verified_cases':words,'largest_observed_steps':maxSteps,
            'smallest_observed_linear_bound_slack':upperSlack,'exact_cost_rows_sha256':digest.hexdigest()}
if __name__=='__main__':print(json.dumps(run(),sort_keys=True))
