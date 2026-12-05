"""Receipt replay using independent doubling for normalized Chebyshev traces and per-exponent classes."""
import hashlib,json
from fractions import Fraction
from math import gcd,isqrt
from pathlib import Path
here=Path(__file__).resolve().parent
read=lambda n:json.loads((here/n).read_text())
def trace(z,n,m=None):
    if n==0: return (2%m,z%m) if m else (2,z)
    a,b=trace(z,n//2,m)
    out=(a*b-z,b*b-2) if n%2 else (a*a-2,a*b-z)
    return tuple(v%m for v in out) if m else out

def sieve(step,abc,z,L,left):
    a,b,c=abc;p,k,cyc=step['p'],step['k'],step['period']
    assert p>=2 and all(p%i for i in range(2,isqrt(p)+1))
    den=4*a*b;vp=1
    while den%p==0:den//=p;vp*=p
    mod=p**k;ext=mod*vp
    assert trace(z,cyc,ext)==(2%ext,z%ext)
    sq=set(pow(i,2,mod) for i in range(mod)); d=gcd(L,cyc);assert step['projected_period']==d
    good=set()
    for i in range(cyc):
        v=trace(z,i,ext)[0]
        num=(b-a)*v*v-4*b
        if num%vp:continue
        x=(num//vp)*pow(den,-1,mod)%mod
        if (1+a*x)*(1+b*x)*(1+c*x)%mod in sq:good.add(i%d)
    nxt=[i for i in left if i%d in good]
    assert len(nxt)==step['remaining']
    return nxt

def main():
    old=(here/'../chebyshev/prior-models.json').read_bytes()
    blob=hashlib.sha1(b'blob '+str(len(old)).encode()+b'\0'+old).hexdigest()
    assert blob=='61b22d59cf1900572d4f2afa631f3a21b516c45e'
    oldrows=json.loads(old)['models']; cats={(tuple(r['abc']),x) for r in oldrows for x in r['x']}
    rows=read('results.json')['rows']; seen=set();period={};count={}
    for r in rows:
        abc=tuple(r['abc']);a,b,c=abc;x=r['anchor']; key=abc,x
        assert key in cats and key not in seen;seen.add(key)
        F=lambda h:(a*h+1)*(b*h+1)*(c*h+1)
        assert isqrt(F(x))**2==F(x)
        z=Fraction(4*(c*x+1),b*x+1)-2;assert z==Fraction(r['z']) and z>2 and not r['hits']
        typ=r['result'];count[typ]=count.get(typ,0)+1
        if typ=='complete_denominator':
            D=z.denominator;M=r['max_possible_m'];assert D>1 and 4*(b-a)%D**(2*(M+1))
            for m in range(1,M+1):
                zz=trace(z,m)[0]; h=((b-a)*zz*zz-4*b)/(4*a*b)
                if h.denominator==1 and h>0:assert isqrt(F(int(h)))**2!=F(int(h))
        elif typ=='complete_period':
            d=r['obstructing_modulus'];cyc=r['period'];assert (4*a*b)%d==0
            z=int(z);assert trace(z,cyc,d)==(2%d,z%d)
            for i in range(cyc):assert ((b-a)*trace(z,i,d)[0]**2-4*b)%d
        else:
            assert typ=='direct_m1_to_64' and z.denominator==1
            period[key]=int(z)
    assert cats==seen
    extras={(tuple(r['abc']),r['anchor']):r for r in read('refined.json')}
    finished=set()
    for r in read('period.json'):
        abc=tuple(r['abc']);key=abc,r['anchor'];assert key in period and key not in finished
        z=period[key];L=r['period'];left=range(L)
        for st in r['steps']:left=sieve(st,abc,z,L,left)
        assert len(left)==r['possible_exponent_classes']
        if left:
            rr=extras[key];assert rr['original_classes']==left
            for stage in rr['stages']:
                nl=stage['mod'];assert nl%L==0
                left=[u+j*L for u in left for j in range(nl//L)];L=nl
                assert len(left)==stage['lifted']
                for st in stage['steps']:left=sieve(st,abc,z,L,left)
        assert not left;finished.add(key)
    assert finished==set(period)
    return dict(verified=True,catalog_blob=blob,models=len(oldrows),anchors=len(seen),
                finite_denominator=count['complete_denominator'],single_modulus=count['complete_period'],
                simultaneous_local_sieves=len(finished),positive_candidates=0,
                tested_exponent_set='all positive integers',matrix_power_orbit_check='independent exact recursive doubling of consecutive traces')
print(json.dumps(main(),indent=2))
