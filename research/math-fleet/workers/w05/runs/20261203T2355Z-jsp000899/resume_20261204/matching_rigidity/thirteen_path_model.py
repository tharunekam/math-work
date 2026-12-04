"""Exact unit-edge chord expressions and forced rank equalities for a diameter path."""
from collections import Counter,defaultdict
from itertools import combinations
from functools import lru_cache
from thirteen_path_words import words

def model(b):
    labels=sorted(set(b)-{0});n=len(labels)
    ranks={};polys={}
    path=[(5+6*i)%13 for i in range(13)]
    assert path[-1]==12
    freq=tuple(b.count(v) for v in labels)
    zero=tuple(0 for _ in labels)
    for u in range(13):
        for v in range(u+1,13):
            c=Counter({zero:v-u})
            for j in range(u,v):
                exp=[0]*n
                for k in range(j+1,v):
                    t=b[path[k+1]]
                    exp[labels.index(t)]+=1
                    c[tuple(exp)]+=2*(-1)**(k-j)
            i=path[u];d=(path[v]-i)%13
            if d>6:i=path[v];d=13-d
            polys[i,d]={e:k for e,k in c.items() if k}
            lo=d;hi=d+2
            if d==6:lo=hi=7 if i==12 else 8
            else:
                if (i-12)%13+d<=6:hi=d+1
                if d==5 and i in (0,6,12):lo=max(lo,6)
                if d==1 and b[i]:lo=hi=b[i]
            ranks[i,d]=[lo,hi]
    for size in [2,5]:
        order=[]
        for i in range(13):
            if size==2 and i in (12,0,1,2,3,6,7,8,9):
                l,r=sorted((b[i],b[(i+1)%13]));key=(l,r,-b[(i+7)%13]);assert l>=1 and key[-1]<=-1
                order.append(((i,size),key))
                ranks[i,size][0]=max(ranks[i,size][0],r+1)
            if size==5 and i not in (0,6,12):
                x,y=sorted((b[(i+5)%13],b[(i+12)%13]));assert x>0
                order.append(((i,size),(-x,-y)))
        for increase in [True,False]:
            order.sort(key=lambda x:sum(x[1]),reverse=not increase)
            for j,k in order:
                for j1,k1 in order:
                    if k==k1:continue
                    if all(x<=y for x,y in zip(k1,k)):
                        if increase:ranks[j][0]=max(ranks[j][0],ranks[j1][0]+1)
                        else:ranks[j1][1]=min(ranks[j1][1],ranks[j][1]-1)
    if any(l>h for l,h in ranks.values()):return None
    def difference(a,b):
        s={k:a.get(k,0)-b.get(k,0) for k in a.keys()|b.keys()}
        return tuple(sorted((k,v) for k,v in s.items() if v))
    reps={}
    for j,(l,h) in sorted(ranks.items(),key=lambda row:len(polys[row[0]])):
        if l==h and l not in reps:reps[l]=polys[j]
    equations=set()
    for j,(l,h) in ranks.items():
        if not all(r in reps for r in range(l,h+1)):continue
        row=tuple(sorted({difference(polys[j],reps[r]) for r in range(l,h+1)}))
        if () not in row:equations.add(row)
    return freq, sorted(equations,key=lambda r:(len(r),sum(len(v) for v in r),r)),polys
