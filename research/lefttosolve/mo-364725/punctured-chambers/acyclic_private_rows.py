"""Private, literally labeled complementary chart cofactors for every adjacent C7 pair."""
from acyclic_double_interface import adjacent_holes, cyclic_three, incidence, members
from five_set_exchanges_29 import binary_rows, matrix
import json

def determinant(matrix):
    a=[row[:] for row in matrix]
    sign=prev=1
    for j in range(len(a)-1):
        p=next((i for i in range(j,len(a)) if a[i][j]),None)
        if p is None: return 0
        if p!=j:
            a[p],a[j]=a[j],a[p]
            sign=-sign
        for i in range(j+1,len(a)):
            for k in range(j+1,len(a)):
                u=a[j][j]*a[i][k]-a[i][j]*a[j][k]
                assert u%prev==0
                a[i][k]=u//prev
        prev=a[j][j]
    return sign*a[-1][-1]

F,_=cyclic_three()
R,A=matrix(sorted(incidence(F)))
q=binary_rows(A)
# Independently select columns by binary elimination on the transpose.
columns=binary_rows(list(zip(*[A[i] for i in q])))
assert len(q)==len(columns)==35
d=determinant([[A[i][j] for j in columns] for i in q])
assert abs(d)==1
print("third boundary",len(q),"integral minor",d)
n=0
for t,s,coefficient in adjacent_holes():
    F0=sorted(set(F)-{t})
    R=incidence(F0)
    for a in members(t&s):
        first=t^(1<<a);second=s^(1<<a)
        private=sorted(r for r in R if not (r>>a)&1 and r not in (first,second))
        def dense(r):
            values=dict(R[r])
            return [values.get(i,0) for i in range(len(F0))]
        selected=[private[i] for i in binary_rows([dense(r) for r in private])]
        assert len(selected)==26
        rows=[dense(r) for r in selected]
        d1=determinant(rows+[dense(first)])
        d2=determinant(rows+[dense(second)])
        assert abs(d1)==abs(coefficient) and abs(d2)==3
        print(json.dumps(dict(t=t,s=s,apex=a,private=selected,first=d1,second=d2),separators=(",",":")))
        n+=1
assert n==44
