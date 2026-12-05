"""Independently recheck the additional six published isogeny and 60 anchor-power certificates."""
from fractions import Fraction as Q
from math import gcd,isqrt,prod
from pathlib import Path
import hashlib,json
p=Path(__file__).resolve().parent
tb=(p/'../published/table.json').read_bytes(); rows=json.loads(tb)
ans=json.loads((p/'chebyshev.json').read_text());assert ans['table_sha256']==hashlib.sha256(tb).hexdigest()
expected={(tuple(row['abc']),x) for row in rows for x,y in row['marks']}
def pair(n,z,mod=None):
    if n==0:return (2,z) if not mod else (2%mod,z%mod)
    a,b=pair(n//2,z,mod)
    out=(a*b-z,b*b-2) if n%2 else (a*a-2,a*b-z)
    return out if not mod else tuple(v%mod for v in out)
seen=set()
for row in ans['rows']:
    a,b,c=row['abc'];x=row['x'];z=Q(4*(c*x+1),b*x+1)-2
    assert z==Q(row['z']);seen.add(((a,b,c),x))
    why=row['bound']
    if why=='previous catalog certificate':
        old=row['original_result']
        if old['result']=='complete_denominator':M=old['max_possible_m'];why='finite denominator'
        else:
            mod,period=old['obstructing_modulus'],old['period']
            assert z.denominator==1 and 4*a*b%mod==0 and pair(period,int(z),mod)==pair(0,int(z),mod)
            assert all(((b-a)*pair(i,int(z),mod)[0]**2-4*b)%mod for i in range(period))
            continue
    else:M=row.get('greatest_m')
    if why=='finite denominator':
        D=z.denominator; assert D>1 and 4*(b-a)%D**(2*(M+1))
        for i in range(1,M+1):
            h=((b-a)*pair(i,z)[0]**2-4*b)/(4*a*b)
            if h>0 and h.denominator==1:
                f=prod(1+d*int(h) for d in (a,b,c));assert isqrt(f)**2!=f
    elif why=='universal mark nonsquare':
        assert a==1 and c==1+b*(x+1) and isqrt(x)**2!=x
    else:
        assert why=='local residue covers'
        L0=1;mask=[0];z=int(z)
        for st in row['steps']:
            L,prime,k,period=(st[u] for u in ['L','p','k','cycle'])
            if L!=L0:
                assert L%L0==0;mask=[i+j*L0 for i in mask for j in range(L//L0)];L0=L
            v,d=1,4*a*b
            while d%prime==0:d//=prime;v*=prime
            mod=prime**k;ext=mod*v; assert pair(period,z,ext)==pair(0,z,ext)
            sq={i*i%mod for i in range(mod)}; allowed=set(); gc=gcd(period,L)
            for n in range(period):
                h=(b-a)*pair(n,z,ext)[0]**2-4*b
                if h%v:continue
                h=h//v*pow(d,-1,mod)%mod
                if prod(1+i*h for i in (a,b,c))%mod in sq:allowed.add(n%gc)
            mask=[i for i in mask if i%gc in allowed];assert len(mask)==st['remaining']
        assert not mask
assert seen==expected and len(seen)==60
for row in json.loads((p/'new_models.json').read_text()):
    a,b,c=row['abc'];es=[-a*b,-a*c,-b*c]
    A,B,C=-sum(es),es[0]*es[1]+es[0]*es[2]+es[1]*es[2],-prod(es);q=row['psi3_no_root_mod']
    assert all((3*i**4+4*A*i**3+6*B*i*i+12*C*i+4*A*C-B*B)%q for i in range(q))
    assert all(d<0 or isqrt(d)**2!=d for d in row['branch_derivatives'])
print(json.dumps(dict(published_curve_count=len(rows),exact_mark_count=len(seen),all_degree_exclusions_verified=True,extra_isogeny_curves=6,table_sha256=ans['table_sha256']),indent=2))
