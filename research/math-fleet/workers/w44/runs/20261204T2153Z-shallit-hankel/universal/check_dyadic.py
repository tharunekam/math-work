"""Exact identities and bounded independent controls for the unbounded paper proof."""
from collections import Counter
import json
import math
from sympy import Matrix, Poly, eye, symbols, resultant

morphism = {'1': '12', '2': '23', '3': '14', '4': '32'}
letters = list('1234')

def expand(word):
    return ''.join(morphism[z] for z in word)

def block(letter, depth):
    for _ in range(depth):
        letter = expand(letter)
    return letter

def bareiss(A):
    A = [row.copy() for row in A]
    prev, sign, n = 1, 1, len(A)
    for i in range(n-1):
        j = next((j for j in range(i,n) if A[j][i]),None)
        if j is None: return 0
        if j != i: A[i],A[j] = A[j],A[i]; sign = -sign
        piv = A[i][i]
        for u in range(i+1,n):
            for v in range(i+1,n):
                val,rem = divmod(A[u][v]*piv-A[u][i]*A[i][v],prev)
                assert rem == 0
                A[u][v] = val
        prev = piv
    return sign*A[-1][-1]

t = symbols('t'); f=Matrix([1,2,3,4]); I=eye(4)
L,R = (Matrix.vstack(*(I[int(morphism[c][s])-1,:] for c in letters)) for s in (0,1))
S=L+R; assert (L+t*R).det().factor()==t*(t-1)*(t+1)
def ints(M):return [int(e) for e in M]
assert Matrix([[int(x) for x in block(c,2)] for c in letters]).det()==10
assert all(Counter(block(c,3))==dict(zip(letters,(2,3,2,1))) for c in letters)
def pairs(word): return set(zip(word,word[1:]))
legal = set.union(*(pairs(morphism[c]) for c in letters))
while True:
    more = legal | {(morphism[i][-1],morphism[j][0]) for i,j in legal}
    if more == legal: break
    legal = more
assert all(pairs(block(c,5)) == legal for c in letters) and len(legal)==9
v=I[1,:]; table=[]
for h in range(4):
    w=v*(L-R); table.append({'depth':h,'ancestor_counts':ints(v),'difference':ints(w),'wf':int((w*f)[0]),'wLf':int((w*L*f)[0])}); assert list(w*f)!=[0] and list(w*L*f)!=[0]; v=v*S
assert list(v)==[4,6,4,2]
B=lambda x: Matrix([[1-x,x,0],[-x,0,x],[0,1,0]])
T=B(t**4)*B(t**2)*B(t); C=T.diff(t).subs(t,1)
assert T.subs(t,1)==Matrix.zeros(3) and C.det()==8
for r in range(1,5):
    moments=[]; n=8**r
    for c in letters:
        values=list(map(int,block(c,3*r))); moments.append([sum(j**i*value for j,value in enumerate(values)) for i in range(r+1)])
    assert all(len({row[i] for row in moments})==1 for i in range(r))
    factor=math.factorial(r)*8**(r*(r-1)//2)
    assert [row[r]-moments[0][r] for row in moments[1:]]==[factor*z for z in C**r*Matrix([1,2,3])]

controls=[]
for m in range(7):
    N=2**m; word=list(map(int,block('1',m+3))); assert word[N:3*N]==list(map(int,block('2',m)))*2
    polynomial=Poly.from_list(word[N:2*N][::-1],t).as_expr(); product=int(resultant(t**N-1,polynomial,t))
    actual=[]
    for offset in (0,1):
        A=[[word[N+offset+i+j] for j in range(N)] for i in range(N)]
        predicted=(-1)**((N-1)//2+offset*(N-1))*product
        determinant=bareiss(A); assert determinant==predicted and determinant!=0
        actual.append(str(determinant))
    controls.append({'order':N,'shifts':[N,N+1],'determinants':actual})
W=list(map(int,block('1',8))); assert ''.join(map(str,W[186:197]))=='14123212232'; h=bareiss([[W[186+i+j] for j in range(6)] for i in range(6)]); assert h==-210
out={'algebra_checked':'exact integer matrices/polynomials','circulant_checks':controls,'ancestor_table':table,'all_adjacent_pairs_in_every_depth_five_tile':sorted(x+y for x,y in legal),'moment_direct_depth_r':[1,2,3,4],'companion_matrix':C.tolist(),'methodological_obstruction':{'shift':186,'order':6,'word':'14123212232','determinant':h,'excluded_fixed_modulus':105},'scope':'Finite numerical controls; unbounded dyadic theorem from the accompanying determinant factorization.'}
print(json.dumps(out,indent=2,default=int))
