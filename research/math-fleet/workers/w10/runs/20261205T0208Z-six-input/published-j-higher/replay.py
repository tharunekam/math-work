"""Direct integer-root checks, exact polynomial identities, and independent CF coverage tests."""
from fractions import Fraction as Q
from itertools import product
from math import gcd
import json
from sympy import Poly, Symbol, expand, symbols
from third import HERE,corpus,screen,direct,scales


def direct_grid(ratio,Y):
    B,C=ratio.as_integer_ratio();roots=[]
    for u in range(2,Y+1):
        for e in (-1,1):
            # Consecutive u use distinct mathematical variables. Locate the unique exact
            # v by integer sign. Its monotonicity is proved in the paper.
            def G(v):
                w=u+v+e
                return (C-B)*(v*v-1)*(w*w-u*u)-C*(u*u-1)*(w*w-v*v)
            l=u;h=u+1
            while G(h)<0:h=2*h+1
            while l+1<h:
                m=(l+h)//2
                if G(m)<0:l=m
                else:h=m
            if G(h)==0:roots.append((u,h,e))
    return sorted(roots)


def compare_candidates(r):
    B,C=r.as_integer_ratio()
    p=screen(B,C,3000)
    actual=sorted((x['roots'][0],x['roots'][1],x['sign']) for x in p['positive'])
    assert actual==direct_grid(r,3000)
    return actual


def main():
    r,s,a,b,c,e,B,C=symbols('r s a b c e B C')
    S=a+b+c;d=a*b*c;delta=S*S-4*(a*b+a*c+b*c)
    assert expand((delta+4*a*(S-2*a))**2-delta**2-a*8*(S*delta+8*d))==0
    assert expand(sum(delta+4*z*(S-2*z) for z in (a,b,c))+delta)==0
    # Direct expansion in the two centered coordinates for both epsilon signs.
    for e in (-1,1):
        u=(r-e)/3;v=(s-e)/3;w=u+v+e
        expected=(C-B)*s**3*(s+2*r)-C*r**3*(2*s+r)+12*(-(C-B)*s*s+2*B*s*r+C*r*r)+16*e*((2*B-C)*r+(B+C)*s)
        assert expand(81*(C*(w*w-1)*(v*v-u*u)-B*(v*v-1)*(w*w-u*u))-expected)==0
    z=Symbol('z')
    irreducible={};nchecks=0
    for q in corpus():
        B0,C0=q.as_integer_ratio();f=Poly((C0-B0)*z**3*(z+2)-C0*(2*z+1),z)
        assert f.is_irreducible
        irreducible[str(q)]=list(map(int,f.all_coeffs()))
        assert not compare_candidates(q);nchecks+=1
    controls=[]
    # Coprime status and a pair-gcd model, both branches and actual positive r above 34.
    for u,v,e in [(2,3,1),(4,9,1),(38,85,1),(47,73,-1),(86,121,1)]:
        w=u+v+e
        A,B0,C0=u*u-1,v*v-1,w*w-1
        q=Q(C0*(B0-A),B0*(C0-A))
        # A synthetic curve can have a rational limiting ratio; avoid that disjoint case.
        b0,c0=q.as_integer_ratio();f=Poly((c0-b0)*z**3*(z+2)-c0*(2*z+1),z)
        assert not f.ground_roots()
        solutions=compare_candidates(q)
        assert (u,v,e) in solutions
        controls.append(dict(ratio=str(q),root_control=[u,v,e],accepted=solutions))
    # Validate every polynomial-root isolation branch against direct positive-integer evaluation.
    count=0
    for h4,h2,h1 in product(range(-6,7),range(-20,21),range(-16,17)):
        if not h4:continue
        actual={g for g in range(1,25) if h4*g**3+h2*g+h1==0}
        assert scales(h4,h2,h1,24)==actual
        count+=1
    print(json.dumps(dict(direct_integer_sweeps=nchecks,direct_smallest_roots_limit=3000,quartics_irreducible=irreducible,
                          seeded_positive_controls=controls,independent_scale_cubic_cases=count),indent=2))
if __name__=='__main__':main()
