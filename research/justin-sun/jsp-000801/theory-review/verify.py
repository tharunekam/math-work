"""Exact check of the fifteen unambiguous maximum-sum basis families.

The JSON supplies only untrusted sextuples and branching pointers. Every
polyhedral section, inequality, relation and parity implication is reconstructed
with arbitrary-precision integer arithmetic. No numerical or solver dependencies.
"""
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import gcd, lcm
from pathlib import Path
import json

N = 5
unit = tuple(tuple(int(i == j) for j in range(N)) for i in range(N))

def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))

def plus(a, b, s=1):
    return tuple(x + s*y for x, y in zip(a, b, strict=True))

def primitive(v):
    d = gcd(*v)
    if not d:
        return tuple(v)
    if next(x for x in v if x) < 0:
        d = -d
    return tuple(x // d for x in v)

@cache
def rowspace(rows, width):
    # Rational RREF with primitive integer coordinate rows and positive pivots.
    mat = [primitive(v) for v in rows if any(v)]
    rk = 0
    for j in range(width):
        pick = next((i for i in range(rk,len(mat)) if mat[i][j]), None)
        if pick is None:
            continue
        mat[rk],mat[pick] = mat[pick],mat[rk]
        row = mat[rk]
        for i, v in enumerate(mat):
            if i != rk and v[j]:
                mat[i] = primitive(tuple(row[j]*x-v[j]*y for x,y in zip(v,row)))
        rk += 1
    return tuple(mat[:rk])

@cache
def positive_rays(equations):
    # For C = {z >= 0 : H*z=0}, a nonzero extreme ray on its support S
    # must have one-dimensional kernel on S. Conversely all such positive
    # kernel rays lie in C. Every nonnegative kernel vector decomposes into
    # these rays by subtracting a conformal smaller support vector.
    rays=[]
    for size in range(1,min(N,len(equations)+1)+1):
        for subset in combinations(range(N),size):
            restricted=tuple(tuple(v[i] for i in subset) for v in equations)
            mat=rowspace(restricted,size)
            if len(mat) != size-1:
                continue
            pivots=[next(i for i,x in enumerate(row) if x) for row in mat]
            free=next(i for i in range(size) if i not in pivots)
            values=[0]*size
            values[free]=lcm(*(row[j] for row,j in zip(mat,pivots)))
            for row,j in zip(mat,pivots):
                values[j]=-row[free]*(values[free]//row[j])
            if min(values)<=0:
                continue
            v=[0]*N
            for j,x in zip(subset,values):
                v[j]=x
            rays.append(primitive(v))
    return tuple(rays)

@cache
def six_relations(forms):
    # Enumerate disjoint left and right subsets. Equality of two arbitrary
    # subset sums cancels their intersection. Each selected form is odd, so
    # the parity of the two cardinalities must agree, including an empty side.
    sums=[(0,)*N]
    for form in forms:
        sums += [plus(v,form) for v in sums]
    out=set()
    for a in range(1,64):
        for b in range(a):
            if a&b or (a.bit_count()-b.bit_count())%2:
                continue
            out.add(primitive(plus(sums[a],sums[b],-1)))
    return out

def verify_case(case,doc):
    triples=list(combinations(range(N),3))
    pairs=[(0,4),(1,4),(2,4),(3,4),(2,3)]
    chosen_triples=[t for j,t in enumerate(triples) if case >= 10 or j != case]
    chosen_pairs=range(4) if case < 10 else [*combinations(range(4),3),(2,3,4)][case-10]
    forms=list(unit)
    A=[unit[0]]+[plus(unit[i],unit[i-1],-1) for i in range(1,N)]
    for i,j,k in chosen_triples:
        row=plus(plus(unit[i],unit[j]),unit[k],-1)
        forms.append(row)
        A += [plus(unit[i],row),plus(unit[i],row,-1)]
    for idx in chosen_pairs:
        row=tuple(1 if j in pairs[idx] else -1 for j in range(N))
        forms.append(row)
        A += [plus(unit[0],row),plus(unit[0],row,-1)]
    assert len(forms)==18
    # A measured b lies in the interior of the simplicial cone with these
    # supplied rays: each coordinate dual is a positive multiple of one
    # input inequality, as checked explicitly below. We only require this
    # containment direction and we verify both directions at the root.
    basis=tuple(tuple(v) for v in doc['rays'])
    assert len(basis)==N and len(rowspace(basis,N))==N
    dual=tuple(tuple(dot(h,r) for r in basis) for h in A)
    assert min(map(min,dual))>=0 and all(any(v) for v in dual)
    for j in range(N):
        assert any(tuple(bool(x) for x in v)==unit[j] for v in dual)
    forbidden={primitive(v) for v in product((-1,0,1),repeat=N) if any(v)}
    for f,g in combinations(forms,2):
        forbidden.update((primitive(plus(f,g)),primitive(plus(f,g,-1))))
    assert (0,)*N not in forbidden
    counts=Counter()
    @cache
    def apply_root(h):
        return tuple(dot(h,v) for v in basis)
    @cache
    def prove(node,equations):
        counts['states']+=1
        z=positive_rays(equations)
        if not z or any(not any(v[i] for v in z) for i in range(N)):
            counts['empty']+=1; return
        original_rays=[tuple(sum(v[j]*basis[j][i] for j in range(N)) for i in range(N)) for v in z]
        if any(all(dot(h,v)==0 for v in original_rays) for h in forbidden):
            counts['forbidden']+=1; return
        if len(z)==1 and any(x%2==0 for x in primitive(original_rays[0])):
            counts['parity']+=1; return
        label=doc['nodes'][node]
        six=label['six']; assert isinstance(six,list) and len(six)==len(set(six))==6 and all(0<=i<18 for i in six)
        allowed=0
        for h in six_relations(tuple(forms[i] for i in six)):
            if h in forbidden or sum(h)%2:
                continue
            vals=[dot(h,v) for v in original_rays]
            assert any(vals), (case,node,six,h,'sextuple already dependent')
            if min(vals)>=0 or max(vals)<=0:
                continue
            allowed+=1
            child=label['children'][','.join(map(str,h))]
            eq=rowspace(equations+(apply_root(h),),N)
            assert len(eq)==len(equations)+1
            prove(child,eq)
        counts['split' if allowed else 'dissociated']+=1
    prove(doc['root'],())
    return dict(case=case,counts=dict(counts),verified=True)

if __name__=='__main__':
    path=Path(__file__).resolve().parent
    hints=json.loads((path/'hints.json').read_text())
    assert len(hints)==15
    for i,doc in enumerate(hints):
        print(json.dumps(verify_case(i,doc)),flush=True)
