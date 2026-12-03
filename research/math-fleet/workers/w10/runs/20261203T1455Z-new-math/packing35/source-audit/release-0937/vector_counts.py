from itertools import product
from collections import Counter
Q=((-1,-1),(-1,1),(1,-1),(1,1))
R=((-1,0),(0,1),(1,0),(0,-1))
def rep(v,pts):
    out=[]
    for a in (1,-1):
        for b in (1,-1):
            for sw in (0,1):
                d={((b*y,a*x) if sw else (a*x,b*y)):xv for (x,y),xv in zip(pts,v)}
                out.append(tuple(d[q] for q in pts))
    return min(out)
def counts():
    buckets={lo:[set(),set(),set(),set(),Counter()] for lo in (11,12)}
    for a,b,c,d in product(range(2,10),repeat=4):
        q=(a,b,c,d);s=sum(q);x=15-s
        if x<0 or min(a+b,a+c,b+d,c+d)<5:
            continue
        for lo,bags in buckets.items():
            if s<lo:
                continue
            bags[0].add(q+(x,));bags[1].add(rep(q,Q)+(x,));bags[4][x]+=1
            for n,e,south,w in product(range(x+1),repeat=4):
                mid=x-n-e-south-w
                if mid not in (0,1):
                    continue
                val=q+(n,e,south,w,mid)
                bags[2].add(val);bags[3].add(rep(val,Q+R+((0,0),)))
    answer={lo:([len(x) for x in data[:4]],dict(sorted(data[4].items()))) for lo,data in buckets.items()}
    return answer
if __name__=='__main__':
    print(counts())
