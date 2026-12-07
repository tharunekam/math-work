"""Verify a four-chromatic triangle-free equality weighting of minimum degree exactly 3/10."""
from fractions import Fraction as F
from itertools import product
import json

def graph():
    # Vertices 2i and 2i+1 are u_i,v_i; 10+2i and 11+2i are L_i,R_i.
    M=[set() for _ in range(20)]
    def join(a,b):
        assert a!=b
        M[a].add(b);M[b].add(a)
    for i in range(5):
        lo=(i-1)%5;hi=(i+1)%5
        for a in (0,1):
            for b in (0,1):
                join(2*i+a,2*hi+b)
        for a in (0,1):
            join(10+2*i,2*lo+a);join(11+2*i,2*hi+a)
        join(10+2*i,2*hi);join(11+2*i,2*lo+1)
        for k in (-1,1,2):
            join(10+2*i,11+2*((i+k)%5))
    return M

def extension(M,initial,k):
    colors=dict(initial)
    def go():
        if len(colors)==len(M):
            return tuple(colors[i] for i in range(len(M)))
        def available(v):
            return set(range(k))-{colors[i] for i in M[v] if i in colors}
        v=min((i for i in range(len(M)) if i not in colors),key=lambda i:(len(available(i)),-len(M[i]),i))
        for c in available(v):
            colors[v]=c
            tmp=go()
            if tmp is not None:
                return tmp
            del colors[v]
        return None
    return go()

def main():
    m=graph();p=[F(1,10)]*10+[F(0)]*10
    assert all(i not in ne and all(i in m[j] and not ne&m[j] for j in ne) for i,ne in enumerate(m))
    assert all(sum(p[j] for j in m[i])==(F(2,5) if i<10 else F(3,10)) for i in range(20))
    cc=(0,0,1,1,0,0,1,1,2,2,0,0,1,1,0,2,1,3,2,2)
    assert all(cc[i]!=cc[j] for i,ne in enumerate(m) for j in ne)
    assert extension(m,{},3) is None
    cases=[(0,0,1,1,0,0,1,1,2,2),(0,1,2,2,0,0,1,1,2,2),(0,1,2,2,1,1,0,0,2,2)]
    seen=set()
    for t in cases:
        assert extension(m,dict(enumerate(t)),3) is None
        from itertools import permutations
        for shift in range(5):
            for perm in permutations(range(3)):
                seen.add(tuple(perm[t[2*((i//2+shift)%5)+(i%2)]] for i in range(10)))
    base={t for t in product(range(3),repeat=10) if all(t[i]!=t[j] for i in range(10) for j in m[i] if j<10)}
    assert seen==base and len(base)==90
    values=[]
    for x in product((0,F(1,10),F(1,5)),repeat=5):
        if sum(x)==F(1,2) and x.count(F(1,10))==1:
            values.append(sum(x[i]*x[(i+1)%5] for i in range(5)))
    assert len(values)==30 and min(values)==F(1,50)
    support={0,1,3,6,7}; ghosts={10+i for i in support}
    counts=[sum(j in m[i] for i in group for j in group if i<j) for group in [support,ghosts]]
    cross=sum(j in m[i] for i in support for j in ghosts)
    assert counts==[2,2] and cross==2
    assert all(len(m[i]&set(range(10,20)))==3 for i in range(20))
    assert all(len(m[i]&set(range(10)))==(4 if i<10 else 3) for i in range(20))
    return dict(explicit_half_positive=sorted(support),explicit_half_ghosts=sorted(ghosts),
        selected_edges={'positive':counts[0],'cross':cross,'ghosts':counts[1]},
        proper_fiber_sizes=['k','1'],proper_order='10(k+1)',proper_minimum_degree='3(k+1)',
        explicit_half_edges='2k^2+2k+2',vertices=20,edges=sum(map(len,m))//2,triangle_free=True,chromatic_number=4,
        coloring=cc,representative_positive_colorings=cases,distinct_positive_three_colorings=len(base),
        minimum_degree=6,weighted_minimum_degree="3/10",weighted_support_value="1/50",
        endpoint_half_tests=len(values),row_masks=[sum(1<<j for j in ne) for ne in m])

if __name__=='__main__':
    print(json.dumps(main(),sort_keys=True,indent=2))
