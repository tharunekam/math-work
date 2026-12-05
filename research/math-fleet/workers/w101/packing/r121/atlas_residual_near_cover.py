"""Repair near prefix covers by exact area-preserving reassignment of original labels."""
from collections import defaultdict,Counter
from itertools import combinations,product


def nearby_allocations(n,sides,starting,max_extra):
    if len(sides)!=3: raise ValueError('This enumerator accepts three boards')
    if sum(s*s for s in sides)!=n*(n+1)*(n+2)//3:raise ValueError('Prefix area differs from board area')
    fixed=[];flex=[];anchor=[0,0,0];areas=[0,0,0]
    for k in range(1,n+1):
        bit=1<<(k-1);a=k*(k+1)
        owners=[i for i,m in enumerate(starting) if m&bit]
        if len(owners)==1:
            i=owners[0];fixed.append((k,bit,a,i));anchor[i]|=bit;areas[i]+=a
        else:flex.append((k,bit,a,owners))
    # A duplicate can retain either home at no additional edit. Missing
    # labels have no home. Sending a duplicate to its absent board costs
    # one additional move and is included explicitly.
    need=defaultdict(list)
    for idxs in product(range(3),repeat=len(flex)):
        cost=0;mask=[0,0,0];added=[0,0,0]
        for (k,bit,a,owners),i in zip(flex,idxs):
            if owners and i not in owners:cost+=1
            mask[i]|=bit;added[i]+=a
        if cost<=max_extra:
            key=(sides[0]**2-areas[0]-added[0],sides[1]**2-areas[1]-added[1])
            need[key].append((cost,tuple(mask)))
    out={}
    for cnt in range(max_extra+1):
        for chosen in combinations(fixed,cnt):
            targets=[[j for j in range(3) if j!=i] for k,b,a,i in chosen]
            for dest in product(*targets):
                delta=[0,0,0];mask=anchor[:]
                for (_,b,a,i),j in zip(chosen,dest):
                    delta[i]-=a;delta[j]+=a;mask[i]^=b;mask[j]|=b
                for cost,f in need.get((delta[0],delta[1]),()):
                    if cost+cnt>max_extra:continue
                    final=tuple(v|w for v,w in zip(mask,f))
                    out[final]=min(out.get(final,999),cost+cnt)
    return out
