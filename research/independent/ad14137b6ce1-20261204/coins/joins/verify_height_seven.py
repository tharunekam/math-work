"""Replay the complete h=7, s>=22 paper corridor. No search for new rows."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import comb,isqrt
from pathlib import Path
import hashlib,json

from finite_bins import dual_bound,histogram
from finite_height_seven import rooms
from h7_low_catalog import banned,weights
from wide_bin_moments import moments

HERE=Path(__file__).resolve().parent
R=rooms()


def lower(q,j):
    if q<=2:return F(0)
    if j<min(R[q]):return F(9)
    v=R[q][min(j,max(R[q]))]
    return min(v,F(3,64)) if 64*q<=7*j else v


def exact_prefix_bad(caps):
    """F0,F1 allow a partial lower incoming carry zero/one. Each row is the
    min negative count using at most p positives. The start has free zero or
    one already charged positive terminal. Nondecreasing caps are enforced
    at each actual addition, so prefixes from earlier levels remain valid."""
    m=6;inf=7
    @cache
    def odd(A,B,x,y):
        out=[]
        for p in range(x+1):
            v=min(A[p-1] if p else inf,B[p]+1)
            out.append(v if v<=y else inf)
        return tuple(out+[out[-1]]*(m-x))
    ctr={((0,)*7,(inf,0,0,0,0,0,0)):1}
    old=(0,0)
    for x,y in caps:
        assert old[0]<=x<=m and old[1]<=y<=m
        old=(x,y);nxt=Counter()
        for (A,B),n in ctr.items():
            C=odd(A,B,x,y)
            nxt[A,C]+=n;nxt[C,B]+=n
        ctr=nxt
    assert sum(ctr.values())==1<<len(caps)
    return sum(n for (A,_),n in ctr.items() if A[m]>m)


def main():
    rows=json.loads((HERE/'h7-gate-choices.json').read_bytes())
    future=F(3,64)
    result={}
    for flags in rows:
        s=flags['s'];assert s==63-len(result)
        after=max(lower(q,s-6+q) for q in range(3,7));B=1<<s
        kind=flags['kind']
        if kind=='fingerprint':
            M=sum((7-i)*comb(s,i) for i in range(7))
            W=(4**13-1)//3+2*M*M+1
            reserve=F(0)
            details={'kind':kind,'W':str(W)}
        elif kind=='actual':
            W=flags['W'];d=flags['d'];reserve=F(flags['reserve'])
            ban=banned(s,flags['bits'],reserve)
            bad=((~ban)&((1<<d)-1)&~1).bit_count()
            upper=dual_bound(weights(s,W,d,flags['shift']),bad)
            assert upper<W,(s,upper,W)
            details={**flags,'bad':bad,'upper':str(upper)}
        else:
            l=flags['l'];w=flags['w'];assert 0<l<s and 0<w<s
            W=1<<w
            if kind=='actualcaps':
                reserve=F(flags['reserve']);caps=[]
                for e in range(l-1,-1,-1):
                    pair=[]
                    for offset in (1,0):
                        k=0
                        for q in range(1,7):
                            if q>s-e or F(1<<(l+offset),B)+lower(q,s-e)>=reserve:break
                            k=q
                        pair.append(k)
                    caps.append(tuple(pair))
            else:
                assert kind=='allcaps'
                caps=[(6,6)]*l
                reserve=max(lower(q,s-l+q-1) for q in range(3,7))+F(1<<(l+1),B)
            bad=exact_prefix_bad(caps)
            linear,square=moments(s,6,l,w)
            upper=min(linear+isqrt(4*bad*square),dual_bound(histogram(s,6,l,w),bad))
            assert upper<W,(s,l,w,bad,upper)
            details={**flags,'bad':bad,'upper':str(upper),'W':str(W)}
        future=F(W+128,B)+max(future,reserve,after)
        result[s]={**details,'room':str(future)}
    assert s==22 and future<F(98,100)
    files=['verify_height_seven.py','h7-gate-choices.json','finite_height_seven.py','h7_low_catalog.py','probe_h7_low.py','finite_bins.py','wide_bin_moments.py']
    data={'scope':'height seven corridor at every s>=22, inherited local lemmas and prior room certificates',
          'root_solved':False,'lean_certificate':False,'all_rows_verified':True,'rooms':result,
          'input_sha256':{file:hashlib.sha256((HERE/file).read_bytes()).hexdigest() for file in files}}
    (HERE/'height-seven-receipt.json').write_text(json.dumps(data,indent=2)+'\n')
    print('42 finite rows; Gamma7(22)',future,'=',float(future))


if __name__=='__main__':main()
