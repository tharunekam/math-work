"""Extract and verify the unique witness and the failure corner for each rejected five."""
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
import json

root=Path(__file__).resolve().parent
mask=json.loads((root/'witness_counts.json').read_text())['one_minimizer']
def sign(t):
    a,b,c=t
    return (mask>>(comb(c,3)+comb(b,2)+a))&1
def mix(s):
    for j in s:
        chords=[t for t in combinations(s,3) if t[1]==j]
        f=next((t for t in chords if not sign(t)),None)
        t=next((t for t in chords if sign(t)),None)
        if f and t:return {'middle':j,'false_triple':f,'true_triple':t}
def subsets(n):return combinations(range(8),n)
packets=[]
caps=[];cups=[]
for q in subsets(4):
    a,b,c,d=map(sign,combinations(q,3))
    assert a==b==c or (a==b and c==d) or b==c==d
    packets.append(''.join(map(str,[a,b,c,d])))
    if not (a or b or c or d):caps.append(q)
excluded=[];accepted=[]
for f in subsets(5):
    if all(map(sign,combinations(f,3))):cups.append(f)
    reason=mix(f)
    if reason: excluded.append({'points':f,**reason})
    else: accepted.append(f)
assert not caps and not cups and accepted==[(0,1,2,3,5)] and len(excluded)==55
print(json.dumps({'decimal_mask':mask,'hex_mask':hex(mask),'true_triples':[t for t in subsets(3) if sign(t)],
    'all_quadruples':len(packets),'packet_word_counts':dict(sorted(Counter(packets).items())),
    'four_caps':caps,'five_cups':cups,'sole_zero_based_witness':accepted[0],
    'one_based_witness':[i+1 for i in accepted[0]],'rejected_fives':excluded},indent=2))
