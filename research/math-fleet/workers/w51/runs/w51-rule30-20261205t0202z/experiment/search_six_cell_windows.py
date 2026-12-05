from functools import lru_cache
from itertools import product
import sys
from collections import Counter

def graph(k):
    n = 1 << k
    table = []
    for wall in range(2):
        single = []
        for x in range(n):
            y = (((x << 1) | wall) ^ (x | (x >> 1))) & (n-1)
            z = (((x << 1) | wall) ^ (x | (x >> 1) | (n >> 1))) & (n-1)
            single.append((1 << y) | (1 << z))
        q = []
        for a in range(0,n,8):
            block = [0]
            for bit in single[a:a+8]:
                block += [value | bit for value in block]
            q.append(block)
        table.append(q)
    @lru_cache(maxsize=160000)
    def image(states,wall):
        out = 0
        for b in table[wall]:
            out |= b[states & 255]
            states >>= 8
            if not states:break
        return out
    return image,(1 << n)-1, sum(1 << i for i in range(1,n,2))

def test(w,graph):
    image,full,ones=graph
    state=full
    steps=0
    while True:
        start=state
        for c in w:state=image(state,c)
        steps+=1
        if state==start:break
    marks=[]; counts=[]
    for c in w:
        if c==0 and state & ones and state & ~ones:return
        marks.append('-' if c else str(int(bool(state & ones))))
        counts.append(state.bit_count())
        state=image(state,c)
    return ''.join(marks),steps,counts

if __name__=='__main__':
    k=int(sys.argv[1]);limit=int(sys.argv[2]);g=graph(k)
    for p in range(2,limit+1):
        successes=[]
        for w in product(range(2),repeat=p):
            if w[0] or not any(w):continue
            if any(w[i:]+w[:i] <= w for i in range(1,p)):continue
            a=test(w,g)
            if a:successes.append((''.join(map(str,w)),*a))
        w2=[s for s in successes if '00000000000' not in s[0]*2 and '1111111' not in s[0]*2 and s[0].count('01')>1]
        print(k,p,len(successes),'mixed',len(w2),w2[:4] or successes[:1],flush=True)
