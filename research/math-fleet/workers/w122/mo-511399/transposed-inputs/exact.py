import sys,json
from math import isqrt
from collections import defaultdict,Counter
data=defaultdict(list);total=0;accepted=0
for line in sys.stdin:
    x,a,b,c=map(int,line.split());total+=1
    n=(1+a*x)*(1+b*x)*(1+c*x);y=isqrt(n)
    if y*y==n:data[a,b,c].append([x,y]);accepted+=1
with open('three.jsonl','w') as out:
    for abc,hits in sorted(data.items()):
        if len(hits)>=3:print(json.dumps([abc,hits],separators=(',',':')),file=out)
print(json.dumps(dict(modular_matches=total,exact=accepted,curve_distribution=Counter(map(len,data.values())),
                      five_or_more=[[abc,marks] for abc,marks in data.items() if len(marks)>=5]),indent=2))
