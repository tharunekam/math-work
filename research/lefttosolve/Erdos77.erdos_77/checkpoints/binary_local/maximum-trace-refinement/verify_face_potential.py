from itertools import combinations
from math import comb
import json

def layer_data(t, D, slack):
    m = 2*t
    pairs = comb(m - 1, t)
    rows = []
    for j in range(t, m - 1):
        hits = comb(j, t)
        cap = (D * hits + pairs - 1) // pairs + slack
        if cap < D:
            rows.append((j, hits, cap + 1, comb(m, j)))
    return pairs, rows

def certificate(t, D, slack, q):
    A, rows = layer_data(t, D, slack)
    if not rows:
        return True
    M = max(c for j, h, c, n in rows)
    lhs = sum(n*(q+1)**(M-c)*q**c*(q*A+h)**D for j, h, c, n in rows)
    return lhs < A**D*(q+1)**M*q**D

def best(t, D):
    for slack in range(D+1):
        for q in range(1,17):
            if certificate(t,D,slack,q):
                return slack,q
    raise ValueError((t,D))

def construct(t, D, slack, q):
    m = 2*t
    I = (1 << m) - 1
    pairs = sorted(sum(1 << x for x in v) for v in combinations(range(m),t) if 0 in v)
    A, rows = layer_data(t,D,slack)
    assert A == len(pairs)
    T = [(mask,h,c) for j,h,c,n in rows for mask in range(I) if mask.bit_count()==j]
    M = max((c for mask,h,c in T), default=0)
    hits = [[((u & ~mask)==0 or ((I^u) & ~mask)==0) for mask,h,c in T] for u in pairs]
    weights = [(q+1)**(M-c)*q**c for mask,h,c in T]
    initial = sum(w*(q*A+h)**D for w,(mask,h,c) in zip(weights,T))
    threshold = (q+1)**M*q**D
    assert initial < A**D*threshold
    word = []
    counts = [0]*len(T)
    previous_score = initial
    for r in reversed(range(D)):
        remaining = [w*(q*A+h)**r for w,(mask,h,c) in zip(weights,T)]
        scores = [sum(x*(q+b) for x,b in zip(remaining,row)) for row in hits]
        assert sum(scores) == previous_score
        i = min(range(A), key=scores.__getitem__)
        previous_score = scores[i]
        word.append(pairs[i])
        row = hits[i]
        weights = [w*(q+b) for w,b in zip(weights,row)]
        counts = [v+b for v,b in zip(counts,row)]
    assert previous_score < threshold
    assert all(n<c for n,(mask,h,c) in zip(counts,T))
    profiles=[]
    for j in range(m+1):
        face_counts = [sum((u & ~mask)==0 for u in word)+sum(((I^u) & ~mask)==0 for u in word)
                     for mask in range(I+1) if mask.bit_count()==j]
        assert sum(face_counts)==2*D*comb(m-t,j-t) if j>=t else sum(face_counts)==0
        if j<m:
            num,den=D*comb(j,t),A
            assert max(face_counts)<=(num+den-1)//den+slack
            if j==m-1: assert set(face_counts)=={D}
        else: assert face_counts==[2*D]
        profiles.append([j,min(face_counts),max(face_counts)])
    return {"layer_extremes":profiles,"word":word}

def check():
    tested=[]
    for t,D in [(2,12),(3,20),(3,73),(4,64),(4,127),(5,256),(6,512),(7,1024)]:
        slack,q=best(t,D)
        rec=dict(t=t,D=D,slack=slack,base_denominator=q)
        if t<=4:
            rec.update(construct(t,D,slack,q))
        tested.append(rec)
    return tested

if __name__=="__main__":
    print(json.dumps(check(),indent=2))
