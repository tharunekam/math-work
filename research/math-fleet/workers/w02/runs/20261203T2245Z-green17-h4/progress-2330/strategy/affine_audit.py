"""Analyze affine reuse of transitive RUP proof supports in the actual H4 prefix."""
from collections import Counter
from functools import reduce
from math import gcd
from pathlib import Path
import json
here=Path(__file__).resolve().parent
src=here.parent/'certificate'
rows=[tuple(map(int,l.split()[:-1])) for l in (src/'h4.cnf').read_text().splitlines()[1:]]
data={}
for i,c in enumerate(rows,1):
    pos={abs(x) for x in c}
    guards=0
    if i>19182+2278 and i<=19182+2278+139:
        pos.add(279)
        guards |= 1
    elif i==21600:
        guards |= 2
    elif i==21601:
        guards |= 4
    elif i==21602:
        pos.update([277,278])
        guards |= 6
    data[i]=(min(pos),max(pos),guards,reduce(gcd,(x-min(pos) for x in pos),0))
facts=[]
for line in (src/'sample.lrat').read_text().splitlines():
    id,*w=line.split()
    if w[0]=='d':continue
    z=w.index('0')
    c=list(map(int,w[:z])); hints=list(map(int,w[z+1:-1]))
    parents=[data[h] for h in hints]
    a=min([min(abs(x) for x in c)]+[q[0] for q in parents])
    b=max([max(abs(x) for x in c)]+[q[1] for q in parents])
    g=reduce(gcd,[abs(x)-a for x in c]+[q[0]-a for q in parents]+[q[3] for q in parents])
    guard=reduce(lambda x,y:x|y,[q[2] for q in parents],0)
    data[int(id)]=(a,b,guard,g)
    stride=(b-a)//g
    # Every valid affine embedding of the primitive support in the 279-cell universe.
    copies=2*sum(279-k*stride for k in range(1,279//stride+1))
    facts.append((int(id),len(c),a,b,g,guard,copies))
def stat(xs):
    s=sorted(xs); return {'min':s[0],'median':s[len(s)//2],'p90':s[9*len(s)//10],'max':s[-1]}
print(json.dumps({'learned':len(facts),'width':stat([x[1] for x in facts]),'proof_support_span':stat([x[3]-x[2] for x in facts]),'gcd':dict(Counter(x[4] for x in facts)),'affine_embeddings_including_reflection':stat([x[6] for x in facts]),'guard_bitmask_counts':dict(Counter(x[5] for x in facts)),'span_at_most_139':sum(x[3]-x[2]<=139 for x in facts),'examples':sorted(facts,key=lambda x:(x[3]-x[2],x[1]))[:4]},indent=2))
