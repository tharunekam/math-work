"""Reconstruct all five-ray integer certificates from raw weights and powers."""
from bisect import bisect_left,bisect_right
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb
from pathlib import Path
import hashlib
import json
import numpy as np

here=Path(__file__).resolve().parent
dep=here.parent/'resume-departure'
if not dep.is_dir():dep=here.parent/'coin/resume-departure'
four={int(i):F(x) for i,x in json.loads((here/'height4-tight-room.json').read_bytes())['room'].items()}
three={7:483,8:342,9:252,10:200,11:166,12:149,13:141,14:129,15:122,16:119,17:117}
def g3(s):return F(three.get(s,116),1000)
def ceiling(x):return -((-x.numerator)//x.denominator)

def alphabet(j):
    # Canonical form with capped highest power and distinct binary remainder.
    B=1<<j
    e=sorted(b*B+sum(t) for b in range(5) for z in range(5-b)
             for t in combinations([1<<i for i in range(j)],z))
    assert len(e)==len(set(e))==sum((5-i)*comb(j,i) for i in range(5))
    return e

def forbidden(s,bits,milli,d):
    powers=[1<<i for i in range(bits)]
    b=1<<s;bad=np.zeros(d,dtype=bool)
    for k in range(1,5):
        opposing=np.array(sorted(sum(t) for i in range(k+1) for t in combinations(powers,i)),dtype=np.int64)
        for mask in combinations(powers,k):
            total=0;accepted=True
            for a,p in enumerate(reversed(mask),1):
                total+=p
                if 2**a*p>b:
                    accepted=False;break
                if a<=2:continue
                j=s-(p.bit_length()-1)
                if j<7:
                    accepted=False;break
                margin=g3(j) if a==3 else four[min(36,j)]
                if 1000*total+ceiling(1000*margin)*b>=milli*b:
                    accepted=False;break
            if not accepted:continue
            lo,hi=opposing.searchsorted([total-d+1,total+d])
            diffs=abs(opposing[lo:hi]-total)
            bad[diffs]=True
    bad[0]=False
    return int(bad.sum())

def histogram(E,W,d,shift):
    def count(x):
        return bisect_right(E,shift+W-1-x)-bisect_left(E,shift-x)
    # Maximum inside one bin occurs at its left edge or at an entering event.
    # Bins with no event form constant consecutive runs and are counted in bulk.
    events={}
    for v in E:
        start=shift-v
        i=start//d
        events[i]=max(events.get(i,0),count(start))
        events.setdefault((start+W)//d,0)
    h=Counter();last=None
    for i,peak in sorted(events.items()):
        if last is not None and i>last+1:
            value=count((last+1)*d)
            if value:h[value]+=i-last-1
        b=max(peak,count(i*d))
        if b:h[b]+=1
        last=i
    return h

def tail(s):
    def poly(t):
        n=sum((5-i)*comb(t,i) for i in range(5))
        return 87381+15+2*n*n
    z=[poly(u) for u in range(s,s+9)];r=0
    while z:
        r+=z[0];z=[y-x for x,y in zip(z,z[1:])]
    return F(2*r,1<<s)
def check(receipt):
    rows=receipt['stageRows']
    assert [r[0] for r in rows]==list(range(15,38))
    out=[]
    for s,w,d,shift,bits,milli,K,p,den,claimed in rows:
        computed=2*(d-1-forbidden(s,bits,milli,d))
        assert computed==K,(s,'difference budget',computed,K)
        weights=histogram(alphabet(s),w,d,shift)
        if K==0 and p==0:upper=sum(v*n for v,n in weights.items())
        else:
            assert p>0 and den>0
            numer=p*K
            for v,n in weights.items():
                k=(den*v+p-1)//p
                numer+=n*(den*v*k-p*k*(k-1)//2)
            upper=numer//den
        assert upper==claimed<w,(s,'coverage',upper,claimed,w)
        out.append([s,w,computed,upper]);print(s,upper,w,flush=True)
    assert str(tail(38))==receipt['fingerprintTail38']
    assert 87381==(4**9-1)//3
    final=tail(38)+max(four[36],g3(37))
    rooms={38:final}
    for j in range(15,38):
        charge=F();stages=[]
        for s,w,d,shift,bits,milli,*_ in rows:
            if s<j:continue
            charge+=F(w+14,1<<s)
            stages.append(charge+max(F(milli,1000),four[min(36,s)],g3(s-1)))
        rooms[j]=max(*stages,charge+final)
    assert rooms=={int(k):F(v) for k,v in receipt['room'].items()}
    s=15;B=1<<s;u=19093;t=107;A=B+u
    assert t.bit_count()==5 and (u+t).bit_count()==4 and u+t<B
    C=A
    for h,p in enumerate([64,32,8,2,1],1):
        C+=p
        j=s-(p.bit_length()-1)
        assert (1<<h)*p<=B
        if h==3:assert F(2*A-C,B)>g3(j)
        if h==4:assert F(2*A-C,B)>four[j]
        if h==5:assert F(2*A-C,B)>rooms[j]
    return {'rows':out,'unrolledRoom15':str(rooms[15]),'tail38':str(tail(38)),'family19093':{'s':15,'offset':u,'t':t,'available':str(F(2*A-C,B))},'rootSolved':False,'leanChecked':False}
if __name__=='__main__':
    path=dep/'height5_corridor.json'
    inp=path.read_bytes();r=check(json.loads(inp))
    r['inputSHA256']=hashlib.sha256(inp).hexdigest()
    name='height5-independent-replay.json'
    data=json.loads(inp)
    if data['stageRows'][0][5]<900:
        # For every lifted span, the center is 2^s+19093. The target has
        # room 1+(19093−107)/2^s in units of 2^s, always strictly above one.
        assert all(F(data['room'][str(j)])<1 for j in range(15,39))
        assert all(four[j]<1 for j in range(14,37))
        assert g3(12)<1
        r['family19093']['liftedAllSpansAtLeast15']=True
        name='height5-tight-independent-replay.json'
    (here/name).write_text(json.dumps(r,indent=2)+'\n')
