"""Reconstruct every survivor separately by rational Fermat group arithmetic."""
from pathlib import Path
from fractions import Fraction as F
from sympy import integer_nthroot
from cores import core
from low_index_seeds import add,root3_coordinates

def mul(P,n):
    if n<0:return mul((P[0],-P[1]),-n)
    T=None
    while n:
        if n&1:T=add(T,P)
        n//=2
        if n:P=add(P,P)
    return T

def cube(x):
    sign=1 if x>=0 else -1
    a,ok=integer_nthroot(abs(x.numerator),3)
    if not ok:return None
    b,ok=integer_nthroot(x.denominator,3)
    return F(sign*a,b) if ok else None

def candidate(C,j,m,n):
    dh,H,dv,P,Q,s,b0,e0,a0,c0,idx=C
    t=mul(H,j);r=add(mul(P,m),mul(Q,n))
    if t is None or r is None:return
    upper,neglower=root3_coordinates(t,dh)
    h,u=-s*neglower,s*upper
    z,q=root3_coordinates(r,dv);v=-q
    val=h**3+v**3-b0**3
    y=cube(val)
    if y is None:return
    g=[[b0,e0,v],[a0,c0,z],[h,u,y]]
    # All additive identities independent of positivity and distinctness controls.
    assert all(g[i][l]**3-g[i][0]**3==g[0][l]**3-g[0][0]**3 for i in range(3) for l in range(3))
    return g

def positive(g):
    return bool(g and min(z for row in g for z in row)>0 and len(set(sum(g,[])))==9)

def main():
    for a,b,k in [(35,34,-8),(5,2,9)]:
        T=core(a,b,k)
        # Test both repeated-column and both repeated-row controls.
        for j in T[-1]:
            for m,n in [(1,1),(-1,2)]:
                g=candidate(T,j,m,n);assert g is not None and not positive(g)
        for m,n in [(1,0),(0,1)]:
            for j in [3,4]:
                g=candidate(T,j,m,n);assert g is not None and not positive(g)
        small=[]
        for j in range(-7,8):
            if j==0 or abs(j) in [1,abs(T[-1][1])]:continue
            for m in range(-4,5):
                for n in range(-4,5):
                    if abs(m)+abs(n)<=1:continue
                    g=candidate(T,j,m,n)
                    if g is not None:small.append((j,m,n,positive(g)))
        path=Path(__file__).with_name(f'product_{a}_{b}.txt')
        if not path.exists():
            print('pending',a,b);continue
        hits=0;ws=0
        for line in path.read_text().splitlines():
            j,m,n=map(int,line.split())
            g=candidate(T,j,m,n);hits+=1
            if positive(g):
                ws+=1;print('FULL WITNESS',a,b,j,m,n,g,flush=True)
        print("core",a,b,"eight structural controls passed; direct signed small box",small,"modular survivors reconstructed",hits,"full positive witnesses",ws,flush=True)
if __name__=='__main__':main()
