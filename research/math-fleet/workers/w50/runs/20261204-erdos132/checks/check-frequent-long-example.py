from fractions import Fraction
import json

def orbit(x, y, s, t):
    words = set()
    for i,j,p,q in [(x,y,s,t),(y,x,t,s)]:
        for signx in [-1,1]:
            for signy in [-1,1]:
                words.add((signx*i,signy*j,signx*p,signy*q))
    return words

def coefficient_norm(word):
    i,j,s,t=word
    return (i*i+j*j+2*(s*s+t*t),2*(i*s+j*t))

def ordered_count(n,word):
    i,j,s,t=word
    return (200*n+1-abs(i))*(200*n+1-abs(j))*(21-abs(s))*(21-abs(t))

receipts=[]
for n in [20, 31, 50, 300]:
    assert 142*n+20<=143*n and 142**2>2*100**2
    cardinal=441*(200*n+1)**2
    labels=set()
    minimum=None
    for x in range(143*n,144*n+1):
        for y in range(n,2*n+1):
            vectors=orbit(x,y,1,0)
            assert len(vectors)==8
            norm=coefficient_norm((x,y,1,0))
            assert {coefficient_norm(w) for w in vectors}=={norm}
            assert norm not in labels
            labels.add(norm)
            unordered=sum(ordered_count(n,w) for w in vectors)//2
            assert unordered>cardinal
            minimum=unordered if minimum is None else min(minimum,unordered)
    assert len(labels)==(n+1)**2
    assert minimum-cardinal==987840*n*n+250320*n+1239
    receipts.append(dict(N=n,sites=cardinal,distinct_pinned_frequent_long=len(labels),
        smallest_certified_unordered_multiplicity=minimum))
assert Fraction(1991,10)**2+Fraction(2001,10)**2 < 2*Fraction(1999,10)**2
assert 3360*4 < 200**2
print(json.dumps(dict(exact_frequent_rectangles=receipts,rare_representations_bound=3360,
    rare_rectangle_exact_inequality=True),indent=2))
