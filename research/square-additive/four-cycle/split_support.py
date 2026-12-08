from itertools import combinations
from collections import Counter
masks=range(16)
edges=list(combinations(range(5),2))
def bit(s,i):return (s>>(i-1))&1 if i else 0
def cval(s,e):return bit(s,e[0])^bit(s,e[1])
G=[(a,b) for a,b in combinations(edges,2) if set(a).isdisjoint(b)]
def options(S):
    return [(a,b) for a,b in G if len({(cval(s,a),cval(s,b)) for s in S})<4]
def bmask(args):return sum(1<<s for s in args)
def qlist():
    return [(a,b,[bmask(s for s in masks if (cval(s,a),cval(s,b))==(x,y)) for x in (0,1) for y in (0,1)]) for a,b in G]
if __name__=='__main__':
    qs=qlist()
    for k in range(1,10):
        ct=Counter();ex=None
        for t in combinations(range(1,16),k-1):
            s=(0,)+t; sm=bmask(s)
            cc=sum(any(sm & m==0 for m in L) for a,b,L in qs)
            ct[cc]+=1
            if cc==0:ex=s
        print(k, sorted(ct.items()),ex)
