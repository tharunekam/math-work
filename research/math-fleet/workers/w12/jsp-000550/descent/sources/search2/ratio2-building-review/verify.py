"""Verify the incidence splitting and the kernel of restriction in elliptic two-descent."""
import itertools
import json
from functools import reduce
from operator import xor


def image(cols,v):
    return reduce(xor,(col for i,col in enumerate(cols) if v>>i&1),0)


def transpose(cols,output_size):
    return [sum(((c>>i)&1)<<j for j,c in enumerate(cols)) for i in range(output_size)]


def compose(a,b):
    return [image(a,c) for c in b]


def plus(a,b):
    return [x^y for x,y in zip(a,b,strict=True)]


def canonical_blocks(p):
    if not p:
        yield ()
        return
    for q in p[1:]:
        for tail in canonical_blocks(tuple(i for i in p[1:] if i!=q)):
            yield ((p[0],q),)+tail


def isfive(s):
    a=next((i for i in range(6) if s[i]!=i),0)
    z=s[a];k=1
    while z!=a:
        z=s[z];k+=1
    return k==5


def rank(rows):
    piv={}
    for z in rows:
        while z and z.bit_length() in piv:
            z^=piv[z.bit_length()]
        if z:
            piv[z.bit_length()]=z
    return len(piv)


def check_building():
    pairs=list(itertools.combinations(range(6),2))
    match=sorted(canonical_blocks(tuple(range(6))))
    flags=[(m,p) for m in match for p in m]
    G=list(itertools.permutations(range(6)))
    five=[s for s in G if isfive(s)]
    def action(s,f):
        pair=lambda a:tuple(sorted(s[i] for i in a))
        return tuple(sorted(pair(p) for p in f[0])),pair(f[1])
    e=[reduce(xor,(1<<flags.index(action(s,f)) for s in five),0) for f in flags]
    A=[sum(1<<i for i,f in enumerate(flags) if f[1]==p) for p in pairs]
    L=[sum(1<<i for i,f in enumerate(flags) if f[0]==m) for m in match]
    AT=transpose(A,45)
    LT=transpose(L,45)
    idf=[1<<i for i in range(45)]
    idm=[1<<i for i in range(15)]
    tr=compose(A,AT)
    V=compose(plus(idf,tr),L)
    VT=transpose(V,45)
    N=compose(VT,V)
    # Projection to matching augmentation is I plus matching total sum.
    aug=[(1<<i)^32767 for i in range(15)]
    assert compose(AT,A)==idm and compose(AT,V)==[0]*15
    assert compose(N,N)==aug
    R=compose(N,VT)
    assert compose(R,V)==aug
    assert plus(plus(tr,compose(V,R)),e)==idf
    assert compose(AT,e)==[0]*45 and compose(R,e)==[0]*45
    assert compose(aug,R)==R and compose(e,V)==[0]*15
    assert compose(e,e)==e
    assert [rank(k) for k in (A,V,e)]==[15,14,16]
    return {"cosets":45,"pair_rank":15,"matching_augmentation_rank":14,"residual_rank":16,
            "all_matching_inverse_columns":15,"all_identity_columns":45}


def check_cohomology():
    # Solve cocycle and coboundary equations directly for S2 x S4 acting on
    # the three pair partitions of four complementary roots.
    perms=list(itertools.permutations(range(4)))
    G=list(itertools.product(range(2),perms))
    marks=sorted(canonical_blocks(tuple(range(4))))
    idg=G.index((0,tuple(range(4))))
    assert idg==0
    def prod(g,h):
        i,p=g;j,q=h
        return i^j,tuple(p[w] for w in q)
    def act(g,m):
        _,p=g
        return tuple(sorted(tuple(sorted(p[i] for i in s)) for s in m))
    # Nonzero V=F2^2 elements 1,2,3 label the three pair partitions.
    mats=[[1+marks.index(act(g,m)) for m in marks[:2]] for g in G]
    eq=[]
    for i,g in enumerate(G):
        for j,h in enumerate(G):
            k=G.index(prod(g,h))
            for d in range(2):
                eq.append((1<<(2*k+d))^(1<<(2*i+d))^sum(((a>>d)&1)<<(2*j+b) for b,a in enumerate(mats[i])))
    dimz=96-rank(eq)
    bs=[sum((image(m,v)^v)<<(2*j) for j,m in enumerate(mats)) for v in (1,2)]
    dimb=rank(bs)
    assert (dimz,dimb,dimz-dimb)==(3,2,1)
    return {"pair_stabilizer_order":48,"torsion_dimension":2,"cocycle_dimension":dimz,
            "coboundary_dimension":dimb,"inflation_kernel_dimension":dimz-dimb}


print(json.dumps({"building":check_building(),"elliptic_restriction":check_cohomology()},indent=2))
