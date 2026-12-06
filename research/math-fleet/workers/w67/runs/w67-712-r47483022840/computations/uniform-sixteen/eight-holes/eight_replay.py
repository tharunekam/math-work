"""Integer replay for eight-hole signatures and candidate degree rows."""
import itertools
import sys
from collections import Counter
from functools import cache
from five_replay import point_choices, triangle_possible

@cache
def patterns():
    def visit(n,lo,total,sq,prefix):
        if n==0:
            if total==0 and sq==0:
                yield prefix
            return
        for u in range(lo,4):
            if u*u<=sq and n*u<=total:
                yield from visit(n-1,u,total-u,sq-u*u,prefix+(u,))
    result=tuple(visit(16,-3,-5,11,()))
    assert len(result)==5
    return result

@cache
def triple_data(masks):
    holes=tuple(sum(1<<i for i,m in enumerate(masks) if m & (1<<j)) for j in range(8))
    tris=[]
    for i,j,k in itertools.combinations(range(16),3):
        t=(1<<i)|(1<<j)|(1<<k)
        if t in holes: continue
        ex=0
        for h in holes:
            if (h & t).bit_count()==2: ex|=h & ~t
        tris.append((t,i,j,k,ex.bit_count()))
    return holes,tris

def forest_deletion(b,f):
    # Smaller deletion sets yield the cheapest witnesses on this instance.
    for size in range(16):
        for c in itertools.combinations(range(16),size):
            cost=sum(b[i]-1 for i in c)
            if cost>=14: continue
            m=sum(1<<i for i in c)
            if cost+sum(not (h&m) for h in f)<14: return size
    return None

def contracted_partition(b,f):
    support=sorted({i for t in f for i in range(16) if t & (1<<i)})
    for B in itertools.combinations(support,3):
        mask=sum(1<<i for i in B)
        if any(t & mask and t & ~mask for t in f):continue
        a=len(support)-3
        # A clean 2+2 four-set has at most three edges. After contraction
        # every B-root has degree at least its original blank degree.
        for inside_a in range(a*(a-1)//2+1):
            for inside_b in range(4):
                cross=len(support)+13-inside_a-inside_b
                if cross<0 or cross>3*a or cross+2*inside_b<sum(b[i] for i in B):
                    continue
                lhs=3*inside_a+(a*(a-1)//2)*inside_b+2*(a-1)*cross
                if lhs<=9*a*(a-1)//2:break
            else: continue
            break
        else:return True
    return False

def check_record(values):
    masks,b=values[:16],values[16:]
    assert len(b)==16 and sum(b)==58
    types=tuple((m.bit_count(),bi) for m,bi in zip(masks,b))
    holes,triangles=triple_data(masks)
    result=Counter()
    for p in patterns():
        if any(not point_choices(p,h,bi) for h,bi in set(types)):
            result['local']+=1;continue
        f=list(holes)
        for t,i,j,k,m in triangles:
            ty=tuple(sorted((types[i],types[j],types[k])))
            if triangle_possible(p,ty,m): f.append(t)
        cut=forest_deletion(b,f)
        if cut is not None: result['delete'+str(cut)]+=1;continue
        assert contracted_partition(b,f),(masks,b,p,f)
        result['partition']+=1
    return result

if __name__=='__main__':
    n=0;signatures=set();counts=Counter()
    for l in sys.stdin:
        tag,*xs=l.split();xs=tuple(map(int,xs))
        if tag=='degree':
            n+=1;counts.update(check_record(xs))
        else:
            assert tag=='signature' and xs not in signatures
            signatures.add(xs)
            for blank in itertools.product(range(2,7),repeat=3):
                ty=tuple(sorted(zip(xs[:3],blank)))
                assert all(not triangle_possible(p,ty,xs[3]) for p in patterns()),xs
    assert n==3162 and len(signatures)==144
    print(f"Replayed {len(signatures)} rejected triangle signatures and {n} degree rows.")
    print("Histogram exclusions",dict(sorted(counts.items())))
