"""Generate bounded-width consequences from affine copies of earlier H4 RUP proofs."""
from pathlib import Path
from collections import Counter
from functools import reduce
from math import gcd
import json,sys
max_width=int(sys.argv[1]) if len(sys.argv)>1 else 12
plain = len(sys.argv)>2 and sys.argv[2]=="plain"
here=Path(__file__).resolve().parent
src=here.parent/'certificate'
rows=[tuple(map(int,l.split()[:-1])) for l in (src/'h4.cnf').read_text().splitlines()[1:]]
data={}
for i,c in enumerate(rows,1):
    pos={abs(x) for x in c}; guards=set()
    if 21460 < i <= 21599:
        pos.add(279); guards.add(-279)
    elif i==21600: guards.add(278)
    elif i==21601: guards.add(277)
    elif i==21602:
        pos.update([277,278]); guards.update([277,278])
    a=min(pos)
    data[i]=(a,max(pos),guards,reduce(gcd,(x-a for x in pos),0))
def trivial(xs):
    negs={-x for x in xs if x<0}
    for a in negs:
        if 2*a-279 in negs: return True
        for b in negs:
            if a<b and 2*b-a in negs: return True
    return False
all_clauses=set()
counter=Counter()
for line in (src/'sample.lrat').read_text().splitlines():
    id,*w=line.split()
    if w[0]=='d':continue
    z=w.index('0'); c=set(map(int,w[:z]))
    parents=[data[int(x)] for x in w[z+1:-1]]
    a=min([min(abs(x) for x in c)]+[q[0] for q in parents])
    b=max([max(abs(x) for x in c)]+[q[1] for q in parents])
    g=reduce(gcd,[abs(x)-a for x in c]+[q[0]-a for q in parents]+[q[3] for q in parents])
    guards=set.union(*(q[2] for q in parents))
    data[int(id)]=(a,b,guards,g)
    xs=c|guards
    if (plain and guards) or xs.intersection(-x for x in xs) or len(xs)>max_width+3: continue
    span=(b-a)//g
    for stride in range(1,278//span+1):
        for left in range(1,280-span*stride):
            for reflected in ([False] if plain else [False,True]):
                cs={(1 if x>0 else -1)*(left+((b-abs(x))//g if reflected else (abs(x)-a)//g)*stride) for x in xs}
                if cs & {279,-278,-277}: continue
                cs -= {-279,278,277}
                if len(cs)>max_width or trivial(cs): continue
                all_clauses.add(tuple(sorted(cs)))
out=sorted(all_clauses,key=lambda x:(len(x),x))
for row in out:counter[len(row)]+=1
(here/('plain' if plain else 'guarded')).with_suffix('.txt').write_text(''.join(' '.join(map(str,c))+' 0\n' for c in out))
print(json.dumps({'candidates_by_width':dict(sorted(counter.items())),'total':len(out),'max_width': max_width, 'positive_affine_guard_free_only':plain},indent=2))
