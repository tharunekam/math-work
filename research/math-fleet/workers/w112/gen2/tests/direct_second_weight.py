"""Exact finite cross-check of the mixed-pair argument for small binary coboundaries."""
from itertools import combinations
from math import comb
import json

def uniform(m, n):
    return tuple(sum(1 << v for v in s) for s in combinations(range(m), n))

def examine(m, n):
    k=m-n
    ridges=uniform(m,n)
    tops=uniform(m,n+1)
    stars={r: sum(1<<i for i,t in enumerate(tops) if r&t==r) for r in ridges}
    by_star={s:r for r,s in stars.items()}
    basis=[s for r,s in stars.items() if r & 1==0]
    assert len(basis)==comb(m-1,n)
    counts={'first':0,'second':0,'mixed_ridges':0,'near_stars':0}
    c=0
    for j in range(1,1<<len(basis)):
        c ^= basis[(j&-j).bit_length()-1]
        size=c.bit_count()
        if size>2*k-2: continue
        if c in by_star:
            assert size==k
            counts['first']+=1
            continue
        assert size==2*k-2
        counts['second']+=1
        exposed=False
        for r,star in stars.items():
            a=(c&star).bit_count()
            if a<2: continue
            if a==k-1:
                assert (c^star) in by_star
                counts['near_stars']+=1
                exposed=True
            elif a==k:
                assert False,(m,n,c,r,a)
            else:
                assert a==2 and a*(k-a+1)==size
                omission=set()
                outside=c&~star
                while outside:
                    low=outside&-outside
                    t=tops[low.bit_length()-1]
                    assert (r&~t).bit_count()==1
                    omission.add(r&~t)
                    outside-=low
                assert len(omission)==1
                counts['mixed_ridges']+=1
        assert exposed
    return {'m':m,'n':n,'k':k,'nonzero_span':(1<<len(basis))-1,**counts}

rows=[examine(m,n) for m in range(4,10) for n in range(1,m-2)
      if comb(m-1,n)<=21]
print(json.dumps({'parameters':len(rows),'total_nonzero':sum(r['nonzero_span'] for r in rows),
                  'total_first':sum(r['first'] for r in rows),'total_second':sum(r['second'] for r in rows),
                  'total_mixed':sum(r['mixed_ridges'] for r in rows),'total_near':sum(r['near_stars'] for r in rows),
                  'rows':rows},indent=2))
