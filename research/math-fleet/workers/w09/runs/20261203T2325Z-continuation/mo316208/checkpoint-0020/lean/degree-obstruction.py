"""Transfer the incoming/outgoing incidences of exact midpoint cancellations."""
from collections import defaultdict
from itertools import product
from math import lcm
import argparse

parser=argparse.ArgumentParser()
parser.add_argument("bound",type=int)
parser.add_argument("--cap",type=int,default=50000)
args=parser.parse_args()
r=args.bound
D=lcm(*range(1,r+1))
left=defaultdict(list)
for a in product((-1,0,1),repeat=r//2):
    left[sum(x*(D//i) for i,x in enumerate(a,1))].append(a)
offsets=set()
for b in product((-1,0,1),repeat=r-r//2):
    for a in left.get(-sum(x*(D//i) for i,x in enumerate(b,r//2+1)),()):
        offsets.add(tuple(i*x for i,x in enumerate(a+b,1) if x))
R=max(abs(x) for pat in offsets for x in pat)
masks=[(sum(1 << (R+x) for x in pat),sum(1 << (R-x) for x in pat)) for pat in offsets]
def advance(states,target):
    result=set()
    for a,b in states:
        for x,y in masks:
            if not (a&x or b&y) and ((a|x)&1)+2*((b|y)&1)==target:
                result.add(((a|x)>>1,(b|y)>>1))
    return result
states={(0,0)}
for i in range(R):
    states=advance(states,0)
    print('left-pad',i,len(states))
    if len(states)>args.cap:raise SystemExit('resource bound')
states=advance(advance(states,2),1)
print('anchors',len(states))
seen={}
for i in range(2,1000):
    if (0,0) in advance(advance(states,1),2):print('normal finish',i)
    if (0,0) in advance(advance(states,2),1):print('reversed finish',i)
    if not states: print('empty',i);break
    key=frozenset(states)
    if key in seen:print('repetition',i,seen[key]);break
    seen[key]=i
    states=advance(states,3)
    print('interior',i,len(states))
    if len(states)>args.cap:raise SystemExit('resource bound')
