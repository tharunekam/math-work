"""Check the structural chord equalities around any rank-four boundary side."""
from collections import Counter
from itertools import product
from thirteen_leaf_binary import shapes
def screen(w,core,short):
    r=len(w);h=r//2
    H={(i+6)%13 for i in short}
    high={i for i in range(13) if all((i-j)%13 in short for j in range(5))}
    if not high:return
    cover={(i+j)%13 for i in H for j in range(6)}
    HC={(i+j)%13 for i in H for j in range(1,6)}
    SC={i for i in range(13) if all((i-1-j)%13 in short for j in range(4))}
    gaps={core[i]:[(core[(i+h)%r]+j)%13 for j in range(w[i]+1)] for i in range(r)}
    for b in product(*(range(1,3 if i in cover else 5 if i in high else 4) for i in range(13))):
        fourth={i for i in high if b[i]==4}
        if not fourth or len(set(b))<3:continue
        pairs={tuple(sorted((b[(i-1)%13],b[(i+5)%13]))) for i in short}
        pairs.update(tuple(sorted((b[i%13],b[(i+5)%13]))) for s in fourth for i in range(s-4,s))
        if any(a!=b and all(i<=j for i,j in zip(a,b)) for a in pairs for b in pairs):continue
        two=[]
        for i in range(13):
            l,q=sorted([b[(i-1)%13],b[i]])
            m=tuple(sum(b[j]>=k for j in gaps.get(i,())) for k in range(1,5))
            key=(l,q)+tuple(-a for a in m)
            lo=q+1;hi=3 if i in HC else 5 if i in SC else 4
            two.append((key,lo,hi))
        bounds={}
        for key,lo,hi in sorted(two,key=lambda t:sum(t[0])):
            bounds[key]=max([lo]+[v+1 for k,v in bounds.items() if k!=key and all(a<=b for a,b in zip(k,key))])
        if any(bounds[k]>hi for k,lo,hi in two):continue
        yield b

def run():
    total=0
    for w,core,short,cov in shapes():
        high=[s for s in range(13) if all((s-j)%13 in short for j in range(5))]
        if not high:continue
        cases=list(screen(w,core,short))
        print('shape',w,'short',short,'possible rank-four starts',high,'survivors',cases,flush=True)
        total+=len(cases)
    assert total==2
if __name__=='__main__':run()
