"""Equality-partition audit, finite sharp multiplicities, and weighted synchronized fibers."""
from collections import Counter
from itertools import combinations_with_replacement, permutations, product
from math import factorial, isqrt
from random import Random
import json
from verify_critical_gap_matrices import classify, ordinary


def partitions(n):
    def rec(blocks, i):
        if i==n:
            yield tuple(tuple(b) for b in blocks)
            return
        for b in blocks:
            b.append(i)
            yield from rec(blocks,i+1)
            b.pop()
        blocks.append([i])
        yield from rec(blocks,i+1)
        blocks.pop()
    yield from rec([],0)


def merged(matrix, pi):
    return [[sum(row[j] for j in block) for block in pi] for row in matrix]


def periodic_criterion():
    # Standard triangular matrices, with arbitrary rational-row-basis adjustments represented
    # by an invertible integer matrix [[2,3],[-1,2]].
    out={}
    for tag,a,b in [('ordinary',[1,1,1],[1,1,1]),('mix_old',[1,1,-1],[1,1,1]),
                    ('mix_new',[1,1,1],[1,-1,-1]),('both',[1,-1,1],[1,-1,1])]:
        base=[a+[0,0,0],[3,-2,4]+b]
        matrix=[[s*x+t*y for x,y in zip(*base)] for s,t in ((2,3),(-1,2))]
        bad=next((pi for pi in partitions(6) if classify(merged(matrix,pi),3)[1]), None)
        assert (bad is None)==(tag=='ordinary')
        out[tag]={'bounded':bad is None,'failed_partition':bad}
    return out


def sharp_fibers(signed):
    rng=Random(373+int(signed))
    old=[0,1,4]
    fst=[1,1,-1] if signed else [1,1,1]
    snd=[1,-1,-1] if signed else [1,1,1]
    T1=sum(x*e for x,e in zip(old,fst))
    fixed=[a for a in permutations(old) if sum(x*e for x,e in zip(a,fst))==T1]
    earlier=[2,-3,4]
    old_contrib=lambda a: sum(x*e for x,e in zip(a,earlier))
    T2=10**8
    targets=sorted({T2-old_contrib(a) for a in fixed})
    row=old[:]
    for t in targets:
        for trial in range(1000):
            u=rng.randrange(T2//7,T2//3)
            v=rng.randrange(T2//7,T2//3)
            # For the mixed signature choose the two free negative sites.
            sites=[t+u+v,u,v] if signed else [t-u-v,u,v]
            if min(sites)>max(old) and len(set(row+sites))==len(row)+3 and ordinary(row+sites,3):
                row.extend(sites)
                break
        else: raise RuntimeError('no finite witness')
    enum=permutations(row,3) if signed else product(row,repeat=3)
    fst_rows=[a for a in enum if sum(x*e for x,e in zip(a,fst))==T1]
    # Explicitly count without relying on a multiset reconstruction from the old three.
    second={t:[] for t in targets}
    for a in (permutations(row,3) if signed else product(row,repeat=3)):
        n=sum(x*e for x,e in zip(a,snd))
        if n in second:
            second[n].append(a)
    count=sum(1 for a in fst_rows for b in second[T2-old_contrib(a)] if not signed or len(set(a+b))==6)
    exact=factorial(fst.count(1))*factorial(fst.count(-1))*factorial(snd.count(1))*factorial(snd.count(-1))
    assert count==exact and ordinary(row,3)
    return {'row':sorted(row),'matrix':[fst+[0,0,0],earlier+snd],
            'output':[T1,T2],'exact_fiber':count,'distinct_required':signed}


def prime_after(k):
    n=k+1
    while any(n%j==0 for j in range(2,isqrt(n)+1)):
        n+=1
    return n


def polynomial_fiber():
    h,n=3,13
    u=[35,1,-39,3,9,27]
    m=[[1,1,1,1,0,0],[0,0,1,1,1,1]]
    p=prime_after(max(n,2*h*max(map(abs,u))))
    B=2*h*max(map(abs,u))*p+1
    ts=[sum(B**(l-1)*pow(k,l,p) for l in range(1,2*h)) for k in range(n)]
    L=2*h*max(map(abs,u))*max(ts)+2
    K=11
    colors=[[K*(L*(h+1)**(i+1)+a*t) for t in ts] for i,a in enumerate(u)]
    row=[0,1,3]+sum(colors,[])
    # {0,1,3} fails B3 since 3=1+1+1; use this to exercise the direct triple test.
    assert not ordinary(row,3)
    row=[0,1,4]+sum(colors,[])
    assert len(set(row))==len(row) and ordinary(row,3)
    points=list(zip(*colors))
    values={tuple(sum(k*z for k,z in zip(r,x)) for r in m) for x in points}
    assert len(values)==1 and len(set(points))==n
    return {'matrix':m,'row_size':len(row),'all_synchronized_tuples':len(points),
            'prime':p,'radix':B,'exact_ordinary_triples':len(tuple(combinations_with_replacement(row,h)))}


def dense_graft():
    out={}
    for h,old in [(2,[0,1,3]),(3,[0,1,4,13]),(4,[0,1,5])]:
        assert ordinary(old,h)
        q=prime_after(max(h,max(old)))
        B=(h*(h+1)+h+1)*q
        new=[(h+1)*q+pow(t,h,q)+sum(B**(h-l)*pow(t,l,q) for l in range(1,h)) for t in range(q)]
        row=old+new
        assert len(set(row))==len(row) and ordinary(row,h)
        out[h]={'old_size':len(old),'fresh_sites':q,'all_multisets':len(tuple(combinations_with_replacement(row,h)))}
    return out


if __name__=='__main__':
    print(json.dumps({'equality_partitions':periodic_criterion(),'sharp_ordinary':sharp_fibers(False),
                      'sharp_distinct':sharp_fibers(True),'polynomial_synchronized':polynomial_fiber(),
                      'dense_graft':dense_graft()},indent=2))
