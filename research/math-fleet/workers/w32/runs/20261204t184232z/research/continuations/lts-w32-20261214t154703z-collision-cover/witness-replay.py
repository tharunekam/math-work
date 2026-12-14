from math import gcd
from functools import reduce
from itertools import product
import json

def N(a):
    x,y=a
    return (2*x-y)**2//4+3*y*y//4 if y%2==0 else ((2*x-y)**2+3*y*y)//4

def sq(a,b): return N((a[0]-b[0],a[1]-b[1]))

def check(A,B,ps):
    assert len(A)==len(B) and len(set(A+B))==2*len(A)
    M=[[sq(a,b) for b in B] for a in A]
    labels=set(sum(M,[]))
    assert 0 not in labels and reduce(gcd,labels)==1
    div=[sum(l%p==0 for row in M for l in row) for p in ps]
    assert all(0<t<len(A)**2 for t in div)
    for p in ps:
        r,s=[r for r in range(p) if (r*r+r+1)%p==0]
        assert all((x+r*y)%p==0 or (x+s*y)%p==0 for x,y in A+B)
    return {'K':len(labels),'dividing':div,'pin_min':min(map(lambda x:len(set(x)),M)), 'pin_max':max(map(lambda x:len(set(x)),M)),'edges':len(A)**2}

A=[(1,3),(8,17),(0,0)];B=[(2,10),(9,24),(7,0)]
w=check(A,B,[7]);assert w['K']==7 and w['dividing']==[5]
assert sum(sq(a,b)==43 for a,b in product(A,B))==3
assert {sq(a,b) for a,b in product(A,B) if sq(a,b)%7}=={43,337}
A=[(2958,-2689),(-3373,2238),(4861,-62),(-4814,-4967),(-5582,-2039),(-4967,-153),(5582,3543),(4967,4814),(-3543,-5582),(-5647,-2689),(3543,-2039),(3373,5611),(-4861,-4923),(-2958,-5647),(4814,-153),(5647,2958),(5916,11294),(-7086,4078),(9722,9846),(-9628,306),(-5916,5378),(-9722,124),(6746,-4476),(-11294,-5916),(-11222,-4476),(9934,306),(11294,5378),(-6746,-11222),(11222,6746),(9628,9934),(7086,11164),(-9934,-9628)]
B=[(-x,-y) for x,y in A]
q=check(A,B,[7,13,19,109,127]);assert q['K']==163 and q['dividing']==[512]*5
assert set(map(N,A[:16]))=={23934547} and set(map(N,A[16:]))=={4*23934547}
parts=[{sq(a,b) for a,b in product(A[:16],B[:16])},{sq(a,b) for a,b in product(A[:16],B[16:])},{sq(a,b) for a,b in product(A[16:],B[16:])}]
assert sum(map(len,parts))-len(set.union(*parts))==2
q['shell_palettes']=list(map(len,parts));q['cross_shell_overlap']=2
print(json.dumps({'sharp_witness':w,'two_shell_witness':q},sort_keys=True))
