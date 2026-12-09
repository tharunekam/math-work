from math import gcd
import json

def v2(x):
    n=0
    while x%2==0:
        x//=2
        n+=1
    return n

def exact(h, extra=1, remove_pair=False):
    q=1<<h
    Q=q**3
    M=Q*Q-1
    T=(q+1)*extra
    L=(Q-1)*T
    assert M%L==0
    S=M//L
    excluded={q*q//2,q*(q-1)//2} if remove_pair else set()
    assert not remove_pair or extra==1
    best=4*h+1
    rows=set()
    tested=units=0
    for k in range(1,2*h+1):
        if 2*k>best:
            break
        step=1<<(2*h-k)
        for s in range(step,S,2*step):
            tested+=1
            d=L*s-1
            if s in excluded or gcd(d,M)!=1:
                continue
            units+=1
            e=pow(d,-1,M)
            assert (e+1)%L==0
            t=(e+1)//L
            assert 1<=t<S and t not in excluded and d*e%M==1
            # Independent inverse in the reduced chart.
            assert t==(-s*pow(2*T*s+1,-1,S))%S
            k2=2*h-v2(t)
            assert (M-d).bit_count()==h+1+k
            assert (M-e).bit_count()==h+1+k2
            assert k+k2>=h+2
            val=k+k2
            if val<best:
                best=val
                rows=set()
            if val==best:
                rows.add(tuple(sorted([s,t])))
    return dict(h=h,extra=extra,remove_pair=remove_pair,checked=tested,units=units,min_k_sum=best,minimum_complement_sum=2*h+2+best,unordered_minimum_pairs=sorted(rows),number_minimum_pairs=len(rows))

if __name__=='__main__':
    out=[exact(h) for h in range(2,31)]+[exact(20,241),exact(16,1,True)]
    for r in out[:29]:
        h=r['h']
        q=1<<h
        assert r['min_k_sum']==h+2
        assert r['unordered_minimum_pairs']==[(q*(q-1)//2,q*q//2)]
    assert out[-2]['minimum_complement_sum']==83
    assert out[-2]['unordered_minimum_pairs']==[(1817919488,2919235584)]
    assert out[-1]['minimum_complement_sum']==64
    assert out[-1]['unordered_minimum_pairs']==[(2853738624,4160749568)]
    assert sum(r['checked'] for r in out)==233688
    assert sum(r['units'] for r in out)==228693
    print(json.dumps(out,indent=2))
