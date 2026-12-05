"""Independently exercise every short malformed input and valid clause-prefix choices."""
import hashlib
from itertools import product
import json
import random


def enc(n):
    xs=[]
    while n:
        xs.extend((1,n&1));n//=2
    return xs+[0,0]

def clause(c):
    return [b for n,sign in c for b in [sign,*enc(n)]]

def machine(word):
    inp=list(reversed(word));mid=[];budget=[];mode='unary';f='';raw=0
    # Lists represent stacks with their top at the right.
    while inp:
        b=inp.pop();raw+=1
        if mode=='unary':
            if b:budget.append(1)
            else:mode,f='number','N'
            continue
        if mode=='first':
            if not budget:mode='discard';continue
            budget.pop();mid.append(b);mode,f='number','1';continue
        if mode in ('second','third'):
            mid.append(b);f='2' if mode=='second' else '3';mode='number';continue
        if mode=='discard':continue
        mid.append(b)
        if mode=='number':mode='data' if b else 'end'
        elif mode=='data':mode='number'
        elif mode=='end':
            if f=='N':mode,f='number','T'
            else:mode={'T':'first','1':'second','2':'third','3':'first'}[f]
    raw+=1
    while budget:budget.pop();raw+=1
    raw+=1
    while mid:inp.append(mid.pop());raw+=1
    raw+=1
    return list(reversed(inp)),raw

def reference(word):
    word=list(word)
    try: budget=word.index(0)
    except ValueError: return []
    start=budget+1
    def field_end(i):
        while i<len(word):
            head=word[i]
            i=min(i+2,len(word))
            if head==0:break
        return i
    end=field_end(field_end(start))
    for _ in range(budget):
        for _ in range(3):
            if end==len(word):return word[start:end]
            end=field_end(end+1)
    return word[start:end]

def run():
    tally={'all_short_words':0,'valid_instances':0,'max_short_length':17,'maximum_time_bound_slack':0}
    for k in range(18):
        for xs in product([0,1],repeat=k):
            out,m=machine(xs);assert out==reference(xs) and m<=3*k+3 and len(out)<=k
            tally['all_short_words']+=1
            tally['maximum_time_bound_slack']=max(tally['maximum_time_bound_slack'],3*k+3-m)
    rng=random.Random(385);H=hashlib.sha256()
    for n in [0,1,2,3,7,31,32,257,2**128-1]:
        for m in range(10):
            for _ in range(12):
                cs=[[(rng.randrange(65),rng.randrange(2)) for _ in range(3)] for _ in range(m)]
                payload=sum(map(clause,cs),[])
                for t in range(m+1):
                    headers=enc(n)+enc(t);xs=t*[1]+[0]+headers+payload
                    want=headers+sum(map(clause,cs[:t]),[]);out,steps=machine(xs)
                    assert out==want and steps<=3*len(xs)+3
                    H.update(bytes(out));tally['valid_instances']+=1
    tally['valid_output_stream_sha256']=H.hexdigest();print(json.dumps(tally,sort_keys=True))
if __name__=='__main__':run()
