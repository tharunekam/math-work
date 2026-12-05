"""Finite exhaustive replay for direction dependencies and hierarchical matchings."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
import json


@lru_cache(None)
def geometry(n):
    V=1<<n
    edges=[(x,x^(1<<i),i) for i in range(n) for x in range(V) if not x&(1<<i)]
    number={(x,i):z for z,(x,y,i) in enumerate(edges)}
    incident=[[number[x&~(1<<i),i] for i in range(n)] for x in range(V)]
    squares=[sum(1<<z for z in [incident[x][i],incident[x][j],incident[x^(1<<j)][i],
                                incident[x^(1<<i)][j]])
             for x in range(V) for i,j in combinations(range(n),2) if not x&((1<<i)|(1<<j))]
    return edges,incident,squares


def indices(mask):
    return [i for i in range(mask.bit_length()) if mask>>i&1]


@lru_cache(None)
def matching(n,g):
    edges,incident,_=geometry(n);mate={}
    def augment(x,seen):
        for i,z in enumerate(incident[x]):
            y=x^(1<<i)
            if y in seen or not g>>z&1:continue
            seen.add(y)
            if y not in mate or augment(mate[y],seen):
                mate[y]=x;return True
        return False
    for x in range(1<<n):
        if x.bit_count()%2==0:augment(x,set())
    return tuple((x,y) for y,x in mate.items())


def unmatched(n,g):
    return 1-Q(2*len(matching(n,g)),1<<n)


def density(n,g):
    return Q(g.bit_count(),len(geometry(n)[0]))


def dependencies(n,g):
    _,incident,_=geometry(n)
    return tuple(sum(1<<j for j in range(n) if i!=j and any(
        (g>>incident[x][i]^g>>incident[x^(1<<j)][i])&1 for x in range(1<<n))) for i in range(n))


def blocks(pred,U):
    remaining=U;result=[];reach=[(p|(1<<i))&U for i,p in enumerate(pred)]
    for k in indices(U):
        for i in indices(U):
            if reach[i]>>k&1:reach[i]|=reach[k]
    while remaining:
        for i in indices(remaining):
            C=sum(1<<j for j in indices(remaining) if reach[i]>>j&1 and reach[j]>>i&1)
            if not ((reach[i]&remaining)&~C):
                result.append(C);remaining^=C;break
        else:raise AssertionError('SCC ordering failed')
    return result


@lru_cache(None)
def rank(pred,U):
    if U.bit_count()<=1:return 0
    parts=blocks(pred,U)
    if len(parts)>1:return max(rank(pred,c) for c in parts)
    return 1+min(rank(pred,U^(1<<i)) for i in indices(U))


def expand(x,axes):
    return sum(((x>>a)&1)<<i for a,i in enumerate(axes))


def restrict(n,g,axes,base):
    _,incident,_=geometry(n)
    return sum(1<<z for z,(x,y,i) in enumerate(geometry(len(axes))[0])
               if g>>incident[base|expand(x,axes)][axes[i]]&1)


def inspect_step(n,g,old,new):
    m,k=len(old),len(new);N=1<<m
    H=restrict(n,g,old,0);P=restrict(n,g,old+new,0)
    assert all(restrict(n,g,old,expand(y,new))==H for y in range(1<<k))
    A=[restrict(n,g,new,expand(x,old)) for x in range(N)]
    M=matching(m,H);D=set(range(N))
    for x,y in M:
        assert not A[x]&A[y]
        D.remove(x);D.remove(y)
    px=[density(k,a) for a in A];p=sum(px)/N;t=sum((px[x] for x in D),Q(0))/N
    u=unmatched(m,H);v=unmatched(m+k,P)
    assert p<=(1-u)/2+t and v<=u-t and p-Q(1,2)<=u/2-v
    a=max([Q(0)]+[k*(z-Q(1,2)) for z in px])
    assert k*(p-Q(1,2))<=2*a*t<=2*a*(u-v)
    wx=[1-unmatched(k,a) for a in A]
    transfer=sum((wx[x] for x in D),Q(0))/N
    c=max([Q(0)]+[k*(z-Q(1,2))/w for z,w in zip(px,wx) if w])
    assert all(k*(z-Q(1,2))<=c*w for z,w in zip(px,wx))
    assert transfer<=u-v and k*(p-Q(1,2))<=c*transfer<=c*(u-v)


def inspect(n,g,subsets):
    pred=dependencies(n,g);full=(1<<n)-1;parts=blocks(pred,full);largest=max(c.bit_count() for c in parts)
    r=rank(pred,full);V=1<<n;D=Q(2*g.bit_count(),V)-Q(n,2)
    w=1-unmatched(n,g)
    assert 2*D<=largest and 2*D<=(r+1)*w
    if len(parts)==1 and r:
        for i in range(n):
            if rank(pred,full^(1<<i))>=r:continue
            axes=[j for j in range(n) if j!=i]
            f0=restrict(n,g,axes,0);f1=restrict(n,g,axes,1<<i)
            assert 1-(unmatched(n-1,f0)+unmatched(n-1,f1))/2<=w
            q=Q(sum((g>>geometry(n)[1][x][i])&1 for x in range(V)),V)
            assert q<=w
    if largest>=2:assert D<=Q(3,8)*largest
    old=[]
    for part in parts:
        new=indices(part);inspect_step(n,g,old,new);old=old+new
    if subsets:
        _,incident,_=geometry(n)
        pp=[Q(sum((g>>incident[x][i])&1 for x in range(V)),V) for i in range(n)]
        for U in range(1<<n):
            Uplus=sum(1<<i for i in indices(U) if pp[i]>Q(1,2))
            K=max([0]+[c.bit_count() for c in blocks(pred,Uplus)])
            mass=sum(max(Q(0),2*pp[i]-1) for i in indices(U))
            assert mass<=K and (not Uplus or mass<=1+rank(pred,Uplus))
    return largest,r,D


def main():
    report={}
    for n in (1,2,3):
        edges,_,faces=geometry(n);classes=Counter();maxima={};ratios={}
        for g in range(1<<len(edges)):
            if any(g&f==f for f in faces):continue
            k,r,d=inspect(n,g,True);key=f'K={k},r={r}'
            classes[key]+=1;maxima[key]=max(maxima.get(key,d),d)
            w=1-unmatched(n,g)
            if w: ratios[key]=max(ratios.get(key,d/w),d/w)
        report[f'Q{n}']=dict(graphs=sum(classes.values()),class_counts=dict(classes),
                              max_centered_degree={a:str(z) for a,z in maxima.items()},
                              max_centered_degree_per_matched_fraction={a:str(z) for a,z in ratios.items()})
    # Every legal Q1 + Q2 extension, including all unequal and empty fiber choices.
    count=0
    for H in range(2):
        for a in range(15):
            for b in range(15):
                if H and a&b:continue
                _,incident,_=geometry(3);g=0
                for y in range(4):
                    if H:g|=1<<incident[y<<1][0]
                for x,z in enumerate((a,b)):
                    for idx,(u,v,i) in enumerate(geometry(2)[0]):
                        if z>>idx&1:g|=1<<incident[(u<<1)|x][i+1]
                inspect_step(3,g,[0],[1,2]);count+=1
    report['all_Q1_Q2_steps']=count
    for n in range(1,9):
        edges=geometry(n)[0];g=sum(1<<z for z,(x,y,i) in enumerate(edges)
                                    if (x&((1<<i)-1)).bit_count()%2==0)
        assert not any(g&f==f for f in geometry(n)[2])
        assert inspect(n,g,False)==(1,0,Q(1,2))
    report['sharp_triangular_dimensions']=list(range(1,9))
    print(json.dumps(report,indent=2,sort_keys=True))


if __name__=='__main__':
    main()
