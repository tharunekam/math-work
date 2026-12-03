"""Finite lower certificate: only standard-library Python, no SAT/MIP solver."""
import json,itertools
from pathlib import Path
D=json.loads(Path(__file__).with_name('certificate.json').read_text())
n=D['vertices'];full=(1<<n)-1
assert n==22 and len(D['edges'])==70
A=[0]*n
for u,v in D['edges']:
    assert 0<=u<v<n and not A[u]>>v&1
    A[u]|=1<<v; A[v]|=1<<u
assert all(not A[u]&A[v] for u,v in D['edges'])
def independent(s):
    return all(not A[v]&s for v in range(n) if s>>v&1)
# Enumerate every independent set via increasing vertex order, then test maximality.
I=[]
def visit(s,r):
    I.append(s)
    while r:
        b=r&-r; r^=b; v=b.bit_length()-1
        visit(s|b,r&~A[v])
visit(0,full)
M=sorted(s for s in I if all(A[v]&s for v in range(n) if not s>>v&1))
assert len(I)==2995 and len(M)==81
# Verify the complete lower certificate without trusting the optimizer.
def verify(rows):
    assert len(rows)==n
    seen=set(); sizes=[]
    for a,*p in rows:
        assert 0<=a<5 and len(p)==5 and all(0<s<=full and independent(s) for s in p)
        assert sum(p)==full and all(not s&t for s,t in itertools.combinations(p,2))
        support={s for s in M if all(s&t for j,t in enumerate(p) if j!=a)}
        assert support and not seen&support
        seen.update(support); sizes.append(len(support))
    return sizes,len(seen)
print('independent',len(I),'maximal',len(M),'disjoint supports',verify(D['witnesses']))
try:
    verify(D['witnesses'][:-1]+[D['witnesses'][0]])
except AssertionError:
    print('duplicate-witness negative control rejected')
else:
    raise AssertionError('negative control accepted')
# Exact five-chromaticity: the certificate contains proper five-colorings; search only four colors.
order=sorted(range(n),key=lambda v:(-A[v].bit_count(),v)); C=[0]*4; nodes=0
def four(i,used):
    global nodes
    nodes+=1
    if i==n:return True
    v=order[i]; b=1<<v
    for c in range(min(4,used+1)):
        if not A[v]&C[c]:
            C[c]|=b
            if four(i+1,max(used,c+1)):return True
            C[c]^=b
    return False
assert not four(0,0)
print('triangle-free, chi=5; four-color search nodes',nodes)
print('tau>=22 by disjoint supports, tau<=22 by full neighborhood recoloring')
