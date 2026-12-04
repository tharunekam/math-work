"""Use a primitive seventh root model and maximal-clique recursion in characteristic 11."""
from itertools import product
p=11
els=list(product(range(p),repeat=3))
zero=(0,0,0); one=(1,0,0); root=(0,1,0)
def neg(a):return tuple(-x%p for x in a)
def sub(a,b):return tuple((x-y)%p for x,y in zip(a,b))
def mul(a,b):
    c=[0]*5
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    for k in (4,3):
        # zeta^3 = 4*zeta^2+5*zeta+1.
        c[k-1]+=4*c[k];c[k-2]+=5*c[k];c[k-3]+=c[k]
    return tuple(t%p for t in c[:3])

def omega_limit(neighbors):
    # Bron-Kerbosch recursion with a pivot: only maximal cliques are needed.
    maximum=0
    def visit(chosen,candidates,earlier):
        nonlocal maximum
        if chosen+len(candidates)<=maximum:return
        if not candidates:
            maximum=max(maximum,chosen)
            return
        pivot=max(candidates|earlier,key=lambda i:len(neighbors[i]&candidates))
        for v in list(candidates-neighbors[pivot]):
            visit(chosen+1,candidates&neighbors[v],earlier&neighbors[v])
            candidates.remove(v);earlier.add(v)
    visit(0,set(neighbors),set())
    return maximum

def run():
    assert all(mul((a,0,0),mul((a,0,0),(a,0,0))) != ((4*a*a+5*a+1)%11,0,0) for a in range(11))
    half=[one]
    for j in range(6):half.append(mul(half[-1],root))
    assert mul(half[-1],root)==one
    slopes=set(half+[neg(t) for t in half])
    assert len(slopes)==14
    lines={d:{mul(d,r) for r in slopes} for d in els if d!=zero}
    def adjacent(a,b):
        return a[1]!=b[1] and sub(a[0],b[0]) in lines[sub(a[1],b[1])]
    a0=(zero,zero);a1=(one,one)
    choices={(x,y) for y in lines for x in lines[y] if x!=y and adjacent((x,y),a1)}
    assert len(choices)==156
    max_size=0
    for third in choices:
        diag={(h,h) for h in els if adjacent((h,h),third)}
        assert len(diag)==13 and a0 in diag and a1 in diag
        extensions=list(diag|{v for v in choices if adjacent(v,third)})
        graph={i:{j for j,y in enumerate(extensions) if adjacent(x,y)} for i,x in enumerate(extensions)}
        max_size=max(max_size,1+omega_limit(graph))
    assert max_size==15
    print("Candidate off-diagonal thirds:",len(choices))
    print("Largest normalized non-diagonal clique:",max_size)
if __name__=='__main__':run()
