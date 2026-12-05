"""Crosscheck every two-anchor coefficient set shared with the triangle enumeration."""
from collections import defaultdict
from itertools import combinations
from pathlib import Path
from inverse import coefficients
import json

here=Path(__file__).resolve().parent
folder=here.parent/'signature/coeff-24000-anchors-12'
expected=defaultdict(set)
for l in (folder/'input-marks.tsv').read_text().splitlines():
    a,b,c,*xs=map(int,l.split())
    if a<=9 and b<=60:
        for r,s in combinations((x for x in xs if x<=12),2):
            expected[a,b,r,s].add(c)
checked=0
rec_count=0
for a in range(2,10):
    for b in range(a+1,61):
        for r,s in combinations(range(1,13),2):
            got=coefficients(a,b,r,s,b+1,24000)
            assert sorted(expected.get((a,b,r,s),()))==got,(a,b,r,s)
            rec_count+=len(got)
            checked+=1
receipt={'crosschecked_systems':checked,'coefficient_anchor_records':rec_count,'source_table':'signature/coeff-24000-anchors-12/input-marks.tsv','status':'all exact sets agree'}
(here/'crosscheck.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(receipt)
