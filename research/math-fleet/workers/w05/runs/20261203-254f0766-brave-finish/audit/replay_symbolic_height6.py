"""Review all actually selected high-dimension height-six rows independently."""
from fractions import Fraction
from math import isqrt
from hashlib import sha256
import json
from symbolic_bin_replay import HERE,DEP,missing,moments

def read(p):return json.loads(p.read_bytes())
def digest(p):return sha256(p.read_bytes()).hexdigest()
inputs=DEP/'height6_high_stages.json'
compare=DEP/'height6_high_receipt.json'
rows=read(inputs)
expected=read(compare)['rows']
assert [r[0] for r in rows]==list(range(27,55))
assert [r['s'] for r in expected]==list(range(27,55))
r3=[483,342,252,200,166,149,141,129,122,119,117,116]
r4=read(HERE/'height4-tight-room.json')['room']
r5=read(DEP/'height5_corridor.json')['room']
def room(h,j):
    if h==3:return Fraction(r3[min(j,18)-7],1000)
    if h==4:return Fraction(r4[str(min(j,36))])
    return Fraction(r5[str(min(j,38))])
records=[]
terms=[]
for (s,v,w,milli),e in zip(rows,expected):
    reserve=Fraction(milli,1000)
    caps=[]
    for i in reversed(range(v)):
        dim=s-i
        cap=2
        assert 4*(1<<i)<=(1<<s)
        for h in (3,4,5):
            if dim<(15 if h==5 else 7):break
            if Fraction(2**(v+1),2**s)+room(h,dim)>reserve:break
            assert h<=dim
            cap=h
        caps.append(cap)
    assert v+1<=s and caps==sorted(caps)
    miss=missing(tuple(caps))
    b1,b2=moments(s,6,v,w)
    bound=b1+isqrt(4*miss*b2)
    assert (miss,b1,b2,bound)==(e['missing'],e['firstMoment'],e['secondMoment'],e['upper'])
    assert bound<1<<w
    term=max([reserve]+[room(h,s+h-5) for h in (3,4,5)])
    cost=Fraction((1<<w)+30,1<<s)
    terms.append((cost,term))
    records.append([s,miss,b1,b2,bound,(1<<w)-bound])
    print(s,flush=True)
for i,e in enumerate(expected):
    prefix=Fraction()
    options=[]
    for cost,term in terms[i:]:
        prefix+=cost
        options.append(prefix+term)
    options.append(prefix+Fraction(3,64))
    assert max(options)==Fraction(e['room'])
report=dict(status='separate signed carry automaton, ordered-index triple moments and unrolled room check',
    stagesSHA256=digest(inputs),subjectReceiptSHA256=digest(compare),rows=records,
    room27=expected[0]['room'],minimumCoverageSlack=min(r[-1] for r in records),leanChecked=False,rootSolved=False)
(HERE/'symbolic-height6-replay.json').write_text(json.dumps(report,indent=2)+'\n')
print(report['room27'],report['minimumCoverageSlack'])
