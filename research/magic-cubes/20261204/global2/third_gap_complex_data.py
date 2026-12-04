"""Ternary lattice congruences for the conjugate 3-isogeny covers of the small gaps."""
from fractions import Fraction as F
from math import gcd,isqrt,prod
from pathlib import Path
import sympy as sp
from third_gap_descent import decompose,conjugate,eisenstein_descent
from third_gap_specialize import data

def mul(v,w):
    a,b=v;c,d=w;return a*c-b*d,a*d+b*c-b*d

def linear_mod(aa,bb,K,M,p):
    # General integral binary form f=b X^3+3(a-b)X²Y−3aXY²+bY³.
    if K%p==0:
        coeff=[bb,3*(aa-bb),-3*aa,bb]
        if all(t%p==0 for t in coeff):return None
        x=sp.Symbol('x')
        g=sp.Poly.from_list(coeff,gens=x,modulus=p)
        roots=g.ground_roots()
        out=[[1,(-int(r))%p,0] for r in roots]
        if bb%p==0:out.append([0,1,0])
        return out
    if M%p!=0:return None
    t=(aa-bb)*pow(bb,-1,p)%p
    assert (3*bb*t*t+3*aa)%p==0 and (bb*t**3-bb)%p==0
    mus=sp.ntheory.residue_ntheory.nthroot_mod(K*pow(bb,-1,p)%p,3,p,all_roots=True)
    return [[1,t,(-int(r))%p] for r in mus]

def main():
    jobs=[]
    for a,b,k,n,m in [(23,22,-8,1,2),(7,3,9,1,-3)]:
        _,_,_,d,fs,_=data(a,b,k,n,m)
        split=[p for p in fs if p%3==1]
        _,_,vectors=eisenstein_descent(fs)
        for v in vectors:
            nz=next((e for e in v if e),0)
            if nz!=1:continue
            u=(1,0);M=1
            for _ in range(v[0]):u=mul(u,(0,1))
            for p,e in zip(split,v[1:]):
                if not e:continue
                pi=decompose(p)
                u=mul(u,conjugate(pi) if e==1 else pi);M*=p
            aa,bb=u
            assert aa*aa-aa*bb+bb*bb==M
            K=3*d//M
            L=[]
            for p in dict.fromkeys([*fs,3]):
                vals=linear_mod(aa,bb,K,M,p)
                if vals is None:continue
                if not vals:raise ArithmeticError((k,v,p))
                L.append([p,vals])
            jobs.append([k,d,list(v),M,aa,bb,K,L])
            print(k,v,'norm',M,'binary A,B',aa,bb,'K',K,'determinant',prod(p for p,vr in L),'lattices',prod(len(vr) for p,vr in L))
    Path(__file__).with_name('third_gap_complex_input.gp').write_text('jobs='+repr(jobs)+';\n')
if __name__=='__main__':main()
