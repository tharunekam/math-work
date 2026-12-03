"""Independent exact bounds for the all-height 1/10 sparse cone."""
from fractions import Fraction
from math import comb
from itertools import combinations,combinations_with_replacement
from pathlib import Path
import json

def capacity(s,m):
    return sum((m-i+1)*comb(s,i) for i in range(min(m,s)+1))
def missing(m):
    return (4**(2*m+1)-1)//3
def charge(s,h):
    return missing(h-1)+2*capacity(s,h-1)**2+2**h
for s in range(1,10):
    powers=[1<<i for i in range(s+1)]
    for m in range(7):
        es={sum(a) for i in range(m+1) for a in combinations_with_replacement(powers,i)}
        assert len(es)==capacity(s,m)
for m in range(1,5):
    d=missing(m)
    # A positive signed difference with <=m negative digits satisfies
    # P/2^m <= d, where P is its largest remaining power.
    positions=[1<<j for j in range((d*(1<<m)).bit_length())]
    masks={sum(v) for k in range(m+1) for v in combinations(positions,k)}
    assert all(x+d not in masks for x in masks)
# The lower h=5 missing shift improves the generic expression at m=4.
d5=19093
assert 16*d5 < 2**19
x19=[1<<j for j in range(19)]
m4={sum(v) for k in range(5) for v in combinations(x19,k)}
assert len(m4)==5036 and all(x+d5 not in m4 for x in m4)
assert 10**100 < 2**47 * 9**90
assert 1025**3 < 2**32
early=sum((Fraction((s//10+1)*charge(s,s//10),1<<s) for s in range(10,1024)),Fraction())
late=Fraction(320,1<<25)
assert early+late<Fraction(38359,1000000)<Fraction(1,16)
r={'status':'exact arithmetic for paper sparse-cone theorem','ratio':'1/10','finiteFirstDimension':10,'finiteLastDimension':1023,'finiteCharge':str(early),'analyticUpperTail':str(late),'totalUpperBound':str(early+late),'simplerStrictBound':'38359/1000000','universalShift':'(4^(2m+1)-1)/3','heightFiveSpecialShift':19093,'heightFiveMasksChecked':5036,'rootSolved':False,'leanChecked':False}
(Path(__file__).resolve().parent/'sparse-cone-check.json').write_text(json.dumps(r,indent=2)+'\n')
print(float(early),float(early+late),r['simplerStrictBound'])
