"""A finite-control, fixed-tape stack machine for the density header, with bounded tests."""
from fractions import Fraction
from itertools import product
import hashlib
import json
import random

TAPES=('input','digitsRev','nRev','digits','bodyRev','fuel','zeros','unary','toHalf','half','tRev','out')

def instruction(p,q,phase,remainder,head):
    """Read only the first symbol of each tape. All push strings depend only on finite control."""
    nxt=phase;r=remainder;pop=();push={}
    def take(k):return head[k] is not None
    if phase in ('first','second'):
        if not take('input'):nxt='second' if phase=='first' else 'body'
        else:
            nxt=phase+('Data' if head['input'] else 'End');pop=('input',)
    elif phase in ('firstData','secondData'):
        nxt='first' if phase=='firstData' else 'second'
        if take('input'):
            pop=('input',)
            if phase=='firstData':push={'digitsRev':[head['input']],'nRev':[head['input']]}
    elif phase in ('firstEnd','secondEnd'):
        pop=('input',);nxt='second' if phase=='firstEnd' else 'body'
    elif phase=='body':
        if take('input'):pop=('input',);push={'bodyRev':[head['input']],'fuel':[1]}
        else:nxt='readyDigits'
    elif phase=='readyDigits':
        if take('digitsRev'):pop=('digitsRev',);push={'digits':[head['digitsRev']]}
        else:nxt='tick'
    elif phase=='tick':
        if take('fuel'):pop=('fuel',);nxt='borrow'
        else:nxt='halvingStart'
    elif phase=='borrow':
        if not take('digits'):nxt='halvingStart'
        elif head['digits']:pop=('digits',);push={'digits':[0]};nxt='restore'
        else:pop=('digits',);push={'zeros':[1]}
    elif phase=='restore':
        if take('zeros'):pop=('zeros',);push={'digits':[1]}
        else:
            increment,r=divmod(r+p,q);marks=[1]*increment
            push={'unary':marks,'toHalf':marks};nxt='tick'
    elif phase=='halvingStart':nxt='pairEven' if take('toHalf') else 'bodyOut'
    elif phase in ('pairEven','pairOdd'):
        odd=phase=='pairOdd'
        if take('toHalf'):
            pop=('toHalf',);nxt='pairEven' if odd else 'pairOdd'
            if odd:push={'half':[1]}
        else:push={'tRev':[int(odd)]};nxt='restoreHalf'
    elif phase=='restoreHalf':
        if take('half'):pop=('half',);push={'toHalf':[1]}
        else:nxt='halvingStart'
    elif phase=='bodyOut':
        if take('bodyRev'):pop=('bodyRev',);push={'out':[head['bodyRev']]}
        else:push={'out':[0,0]};nxt='tOut'
    elif phase in ('tOut','nOut'):
        k='tRev' if phase=='tOut' else 'nRev'
        if take(k):pop=(k,);push={'out':[1,head[k]]}
        elif phase=='tOut':push={'out':[0,0]};nxt='nOut'
        else:push={'out':[0]};nxt='budgetOut'
    elif phase=='budgetOut':
        if take('unary'):pop=('unary',);push={'out':[1]}
        else:nxt='clear'
    elif phase=='clear':
        pop=tuple(k for k in ('fuel','zeros','digits') if take(k))
        if not pop:nxt='halt'
    else:raise ValueError(phase)
    return nxt,r,pop,push

def operate(p,q,word):
    assert p>0 and q>0
    tapes={k:[] for k in TAPES};tapes['input']=list(reversed(word))
    phase,r='first',0;n=0
    while phase!='halt':
        heads={k:s[-1] if s else None for k,s in tapes.items()}
        phase,r,pop,push=instruction(p,q,phase,r,heads)
        assert 0<=r<q and len(set(pop))==len(pop)
        for k in pop:
            if tapes[k]:tapes[k].pop()
        for k,v in push.items():tapes[k].extend(reversed(v))
        n+=1
        assert 2*n<=100*(p+2)**2*(len(word)+1)**2
    assert all(not tapes[k] for k in TAPES if k!='out')
    return list(reversed(tapes['out'])),n

def bits(n):
    return [(n>>i)&1 for i in range(n.bit_length())]

def frame(ds):return [z for b in ds for z in (1,b)]+[0,0]

def split(word):
    i=0;xs=[]
    while i+1<len(word) and word[i]:
        xs.append(word[i+1]);i+=2
    return xs,word[min(i+2,len(word)):]

def reference(p,q,word):
    ds,rest=split(list(word));_,body=split(rest)
    decoded=sum(b<<i for i,b in enumerate(ds));t=p*min(decoded,len(body))//q
    return [1]*t+[0]+frame(ds)+frame(bits(t))+body

def test():
    H=hashlib.sha256();num=valid=0;max_time=0
    for n in range(10):
        for x in product([0,1],repeat=n):
            for p,q in [(1,3),(2,1),(5,7),(11,3)]:
                y,m=operate(p,q,x);assert y==reference(p,q,x)
                H.update(bytes(y));num+=1;max_time=max(max_time,m)
    rng=random.Random(387)
    for _ in range(220):
        p,q=rng.randrange(1,18),rng.randrange(1,21);d=(p+q-1)//q+rng.randrange(3)
        n=rng.randrange(46);body=[rng.randrange(2) for _ in range(d*n+rng.randrange(8))]
        word=frame(bits(n))+frame(bits(d*n))+body;t=(Fraction(p,q)*n).__floor__()
        y,m=operate(p,q,word);assert y==[1]*t+[0]+frame(bits(n))+frame(bits(t))+body
        H.update(bytes(y));valid+=1;max_time=max(max_time,m)
    print(json.dumps({'arbitrary_word_density_pairs':num,'valid_cases':valid,'largest_observed_abstract_steps':max_time,'output_stream_sha256':H.hexdigest()},sort_keys=True))
if __name__=='__main__':test()
