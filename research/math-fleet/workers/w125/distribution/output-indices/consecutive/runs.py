"""Exact upper bound for consecutive triangular indices realizable as digit differences."""
from fractions import Fraction as F
from functools import lru_cache
from math import lcm
from pathlib import Path
import json

RUN = 58
BASE = 42

def tri(n):
    return n * (n + 1) // 2

def step(mask, digit):
    return ((mask << digit) | (mask >> digit)) & 1023

def read(word, mask=1023):
    for digit in word:
        mask = step(mask, int(digit))
        if not mask:
            break
    return mask

def digits_ok(number):
    return bool(read(str(number)))

def first_states(t):
    q = 10**t
    flags = [digits_ok(y) for y in range(q)]
    starts = []
    run = 0
    for j in range(2*q + RUN - 1):
        run = run + 1 if flags[tri(j) % q] else 0
        if run >= RUN:
            starts.append(j - RUN + 1)
    return starts

@lru_cache(maxsize=15000)
def first_failure(j, q):
    y = tri(j)
    for s in range(RUN):
        if not digits_ok(y % q):
            return s
        y += j + s + 1
    return None

def children(starts, q):
    return sorted(j+h*2*q for j in starts for h in range(10)
                  if first_failure(j+h*2*q,10*q) is None)

def normalize(starts, t):
    q = 10**t
    templates = set()
    for j in starts:
        a = F(j,q).limit_denominator(20000)
        b = j-a*q
        assert 0 < a <= 2 and abs(b) <= 44
        templates.add((a,b))
    return templates

def prove_rejection(a, b, offset, t):
    # For j=(a*10^t+b), twice expansion of its shifted triangle is quadratic in q.
    v = b+offset
    A, B, C = a*a/2, a*(2*v+1)/2, v*(v+1)/2
    den = lcm(A.denominator, B.denominator, C.denominator)
    aa,bb,cc = (int(f*den) for f in (A,B,C))
    q = 10**t
    assert 9*q % (10*den) == 0
    slope = (aa*q+bb) % (10*den)
    if slope*q+cc < 0:
        slope += 10*den
    assert 0 <= slope <= 10*den and 0 <= slope*q + cc < 10*den*q
    assert slope < 10*den or cc<0
    def word(u):
        x=10**u
        assert (slope*x+cc)%den==0
        return str((slope*x+cc)//den).zfill(u+1)
    w=word(t)
    prefix,suffix=w[:10],w[-10:]
    middle=w[10:-10]
    assert middle and len(set(middle))==1
    digit=int(middle[0])
    assert word(t+2)==prefix+middle+str(digit)*2+suffix
    # Both the proposed digit word and the rational residue are affine in 10^u.
    # Equality at t and t+2 proves the formula at all larger u of this parity.
    m=read(middle,read(prefix))
    assert step(step(m,digit),digit)==m and not read(suffix,m)

def witness(j):
    word=str(tri(j))
    paths={z:str(z) for z in range(1,10)}
    for c in word:
        d=int(c)
        refreshed={}
        for z,word_so_far in paths.items():
            for end in {z+d,z-d}:
                if 0<=end<=9:
                    refreshed.setdefault(end, word_so_far+str(end))
        paths=refreshed
    assert paths
    return min(paths.values())

def run():
    starts=first_states(5)
    counts={}
    templates={}
    for t in range(5,BASE+2):
        counts[str(t)]=len(starts)
        if t>=BASE:
            templates[t%2]=normalize(starts,t)
        if t<BASE+1:
            starts=children(starts,10**t)
    failures=0; retained=0
    for t in (BASE,BASE+1):
        for a,b in templates[t%2]:
            for h in range(10):
                c=a+2*h
                if (c/10,b) in templates[(t+1)%2]:
                    retained+=1
                    continue
                j=c*10**t+b
                assert j.denominator==1
                bad=first_failure(int(j),10**(t+1))
                assert bad is not None
                prove_rejection(c,b,bad,t)
                failures+=1
    witnesses=[{'index':j,'triangle':tri(j),'preimage':witness(j)} for j in range(787,844)]
    for row in witnesses:
        w=row['preimage']
        assert int(''.join(str(abs(int(a)-int(b))) for a,b in zip(w,w[1:])))==row['triangle']
    result={'run_length_attained':57,'first_index_in_witness':787,'last_index_in_witness':843,
            'upper_bound_excludes_run':RUN,'initial_lift_counts':counts,'templates':
            {str(parity):[[str(a),str(b)] for a,b in sorted(vals)] for parity,vals in templates.items()},
            'symbolically_rejected_transitions':failures,'retained_transitions':retained,'witnesses':witnesses}
    print(json.dumps(result,indent=2))
if __name__=='__main__':
    run()
