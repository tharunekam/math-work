from plane_scan import test
from itertools import product
from collections import Counter

def conj(i):
    return i//27*27+sum((-(i//3**j)%3)*3**j for j in range(3))
def candidates(d):
    out=set()
    for sig in d:
        for v in product(*(range(n+1) for _,n in sig)):
            if sum(v)!=5:continue
            m={i:e for (i,c),e in zip(sig,v) if e}
            if all(m.get(conj(i))==e for i,e in m.items()):
                out.add(tuple(sorted(m.items())))
    return out
if __name__=='__main__':
    cur=None
    all_tested=[]
    for p,u in ((43,4),(43,5),(43,9),(67,4),(67,17),(103,4),(103,7),(109,10)):
        try: d=test(p,u)
        except ValueError: continue
        new=candidates(d);cur=cur & new if cur is not None else new
        all_tested.append((p,u,d))
        print(p,u,len(new),len(cur))
    p,u,d=all_tested[0]
    for sig in sorted(cur):
        a=dict(sig)
        n=next(N[0] for s,N in d.items() if all(dict(s).get(i,0)>=n for i,n in sig))
        if all(n):print('all four',sig,n)
    print('list',len(cur))
