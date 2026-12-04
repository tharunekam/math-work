"""Fixed-triple search using square classes of the omitted linear factor and generalized Pell orbits."""
from itertools import combinations
from math import gcd,isqrt,prod
from functools import cache
import sys,json
from sympy import factorint
from sympy.solvers.diophantine.diophantine import diop_DN

def squarefree_parts(n):
    fac=factorint(n);q=prod(p**(e//2) for p,e in fac.items());return int(n//q**2),int(q)

def k_classes(a,b,c):
    ps=sorted(int(p) for p in factorint(abs((c-a)*(c-b))))
    return [prod(f) for j in range(len(ps)+1) for f in combinations(ps,j) if gcd(prod(f),c)==1]

@cache
def squares(m):return {i*i %m for i in range(m)}
def possible(a,b,c,k):
    for m in (16,9,25,49,11,13,17,19,23,29,31,37,41,43):
        r={v*k%m for v in squares(m)}
        if not any((c*x+1)%m in r and ((a*x+1)*(b*x+1))%m in r for x in range(m)):return False
    return True

def orbit_heads(u,v,eps,D):
    h,j=eps;u,v=abs(u),abs(v)
    while h*v-j*u>=0:
        u,v=h*u-D*j*v,h*v-j*u
    assert u>0 and v>=0
    H={(u,v)}
    vv=j*u-h*v;uu=h*u-D*j*v
    assert vv>=0 and uu>0
    H.add((uu,vv))
    return H

def search(a,b,c,xmax):
    N=(a-b)**2;umax=2*a*b*xmax+a+b;answers=set()
    stats={'a':a,'b':b,'c':c,'xmax':str(xmax),'tested_classes':[],'local_obstructions':[]}
    for k in k_classes(a,b,c):
        if not possible(a,b,c,k):stats['local_obstructions'].append(k);continue
        D,g=squarefree_parts(a*b*k);heads=set()
        found=set();us=0
        def test(u,v):
            nonlocal us
            us+=1
            if not (a+b<u<=umax) or (u-a-b)%(2*a*b) or v%(2*g):return
            x=(u-a-b)//(2*a*b)
            z=c*x+1
            if z%k or isqrt(z//k)**2!=z//k:return
            assert isqrt((a*x+1)*(b*x+1)*(c*x+1))**2==(a*x+1)*(b*x+1)*(c*x+1)
            found.add(x)
        if D==1:
            for d in range(1,isqrt(N)+1):
                if N%d:continue
                q=N//d
                if (d+q)%2==0:test((d+q)//2,(q-d)//2)
        else:
            eps=tuple(map(int,diop_DN(D,1)[0]));h,j=eps
            assert h*h-D*j*j==1 and h>1 and j>0
            for uu,vv in diop_DN(D,N):
                u,v=int(uu),int(vv);assert u*u-D*v*v==N
                heads.update(orbit_heads(u,v,eps,D))
            # Some library conventions omit v=0 for square norm. Include its orbit explicitly.
            heads.update(orbit_heads(isqrt(N),0,eps,D))
            for u,v in heads:
                while u<=umax:
                    test(u,v);u,v=h*u+D*j*v,j*u+h*v
        answers.update(found);stats['tested_classes'].append({'k':k,'D':D,'seed_orbits':len(heads),'tested_pell_terms':us,'positive_inputs':sorted(found)})
    stats['all_positive_inputs']=sorted(answers);return stats

if __name__=='__main__':
    a,b,c,exp=map(int,sys.argv[1:5]);r=search(a,b,c,10**exp);open(sys.argv[5],'w').write(json.dumps(r,indent=2)+'\n')
    print((a,b,c),len(r['tested_classes']),len(r['local_obstructions']),r['all_positive_inputs'])
