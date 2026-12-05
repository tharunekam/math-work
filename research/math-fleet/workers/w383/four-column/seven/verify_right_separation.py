"""Exhaust the 7-periodic left orbit and compare all cyclic phases."""
from itertools import product
from json import dumps
def predecessor(pair):
    b,c=pair
    return ((b>>1)|((b&1)<<6))^(b|c),b
def symbol(pair,t):
    return tuple((word>>(t%7))&1 for word in pair)
first=(61,85)
states=[]
v=first
while v not in states:
    states.append(v)
    v=predecessor(v)
assert (states.index(v),len(states)-states.index(v))==(8,15)
rows=[]
for d,pair in enumerate(states[1:],1):
    max_match=0
    for a,b in product(range(7),repeat=2):
        k=0
        while k<7 and symbol(first,a+k)==symbol(pair,b+k): k+=1
        max_match=max(max_match,k)
    assert max_match<7
    rows.append([d,*pair,max_match])
assert max(r[3] for r in rows)==6
print(dumps({"first":first,"transient":8,"period":15,"rows":rows},indent=2))
