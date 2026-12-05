"""Search for a contradiction using disjoint missing terms in three overlapping windows."""
from collections import Counter
from random import Random
from pathlib import Path
import json

ROWS=[(sum(1<<(a+j*d) for j in range(4)),a,d) for d in range(1,13) for a in range(38-3*d)]
WINDOWS=[(0,32,18),(6,26,15),(6,32,18)]
MASKS=[((1<<n)-1)<<a for a,n,b in WINDOWS]

def solve():
    random=Random(38)
    stats=Counter()
    def walk(y,z):
        rows=[(m&~y,a,d) for m,a,d in ROWS if m&z==0]
        for r,a,d in rows:
            if not r:
                stats['conflict']+=1
                return ['conflict',a,d]
        for index,((a,n,k),whole) in enumerate(zip(WINDOWS,MASKS)):
            needed=n-k+1-(whole&z).bit_count()
            usable=[row for row in rows if not row[0]&~whole]
            for _ in range(2):
                if _:random.shuffle(usable)
                usable.sort(key=lambda row:row[0].bit_count())
                packing=[]
                taken=0
                for r,st,step in usable:
                    if len(packing)>=needed:break
                    if taken&r==0:
                        taken|=r
                        packing.append([st,step])
                if len(packing)>=needed:
                    stats[f'w{index}']+=1
                    return ['bound',index,packing]
        scores=Counter()
        for r,_,_ in rows:
            w=4**(4-r.bit_count())
            while r:
                bit=r&-r
                scores[bit]+=w * (2+(bit&MASKS[1]!=0))
                r-=bit
        bit=max(scores,key=scores.get)
        stats['split']+=1
        return ['split',bit.bit_length()-1,walk(y|bit,z),walk(y,z|bit)]
    tree=walk(0,0)
    return tree,stats

if __name__=='__main__':
    tree,stats=solve()
    dest=Path(__file__).parent
    (dest/'build/tree.json').write_text(json.dumps(tree))
    print(stats)
