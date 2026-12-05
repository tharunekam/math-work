"""Check all stored nonunit-dependence or actual unit certificates on the physical 25-column matrices."""
import json
import sys
from collections import Counter
from pathlib import Path

def row_coefficient(r,t):
    if r & t != r: return 0
    return (-1)**((r & ((r ^ t)-1)).bit_count())

def signed_determinant(matrix):
    a=[r[:] for r in matrix]
    previous=sign=1
    for j in range(len(a)-1):
        i=next((i for i in range(j,len(a)) if a[i][j]),None)
        if i is None: return 0
        if i!=j: a[i],a[j]=a[j],a[i]; sign=-sign
        pivot=a[j][j]
        for i in range(j+1,len(a)):
            for k in range(j+1,len(a)):
                numerator=a[i][k]*pivot-a[i][j]*a[j][k]
                quotient,remainder=divmod(numerator,previous)
                assert remainder==0
                a[i][k]=quotient
        previous=pivot
    return sign*a[-1][-1]

def rank2(rows):
    p={}
    for r in rows:
        while r:
            i=r.bit_length()-1
            if i not in p: p[i]=r; break
            r ^= p[i]
    return len(p)

out=Counter();seen=set()
for line in Path(sys.argv[1]).read_text().splitlines():
    obj=json.loads(line);tops=tuple(obj["top_simplices"])
    assert len(set(tops))==len(tops)==25 and all(t.bit_count()==4 for t in tops)
    assert tops not in seen;seen.add(tops)
    ridges=Counter(t^(1<<i) for t in tops for i in range(t.bit_length()) if t>>i&1)
    assert min(ridges.values())>=2
    assert rank2([sum(((r&t)==r)<<j for j,t in enumerate(tops)) for r in ridges])==25
    if "determinant" in obj:
        R=obj["selected_ridges"];assert len(set(R))==len(R)==25 and all(r in ridges for r in R)
        assert signed_determinant([[row_coefficient(r,t) for t in tops] for r in R])==obj["determinant"]
        assert abs(obj["determinant"])==1;out["unit"]+=1
    else:
        z=obj["nullvector"];assert obj["prime_divisor"]==3 and len(z)==25 and any(x%3 for x in z)
        assert all(sum(row_coefficient(r,t)*x for t,x in zip(tops,z))%3==0 for r in ridges)
        out["ternary"]+=1
assert out=={"unit":129,"ternary":124}
print(len(seen),dict(out))
