"""Compare each slice survivor to the known orbits and replay every additional exclusion."""
import argparse,csv,json,math
from pathlib import Path
HERE=Path(__file__).resolve().parent
q=2**23
M=q*q-1

def norm(d):
    return min(((d<<i)%(q-1),min((d<<i)%(q+1),(-d<<i)%(q+1))) for i in range(23))

def known():
    orbits={norm(M-1):['inverse']}
    for j in range(2,23,2):
        for family,e in [('Gold',2**j+1),('Kasami',2**(2*j)-2**j+1)]:
            for name,z in [(family,e),('inverse '+family,pow(e,-1,M))]:
                orbits.setdefault(norm(z),[]).append(f'{name} {j}')
    assert len(orbits)==45
    return orbits

def base_product(a,b):
    result=0
    while b:
        if b&1:result^=a
        a<<=1
        if a&q:a^=q+33
        b>>=1
    return result

def tm(x,y):
    a,b=x%q,x//q;c,d=y%q,y//q
    return (base_product(a,c)^base_product(b,d))+q*(base_product(a,d)^base_product(b,c)^base_product(b,d))

def power(x,e):
    y=1
    for bit in bin(e)[2:]:
        y=tm(y,y)
        if bit=='1':y=tm(y,x)
    return y

def check(path,certificate):
    with open(path) as f:rows=list(csv.DictReader(f))
    base={int(r['subfield']) for r in rows}
    assert len(base)==1
    base=base.pop()
    survivors={(int(r['subfield']),int(r['torus'])) for r in rows if r['verdict']=='survives'}
    standard={k:v for k,v in known().items() if k[0]==base}
    assert set(standard)<=survivors
    actual=set()
    with open(certificate) as f:
        for r in csv.DictReader(f):
            s,t,d,o,*xs=map(int,[r[k] for k in 's r d output x0 x1 x2'.split()])
            assert s==base and norm(d)==(s,t) and math.gcd(d,M)==1 and int(r['status'])==6
            pts={y for x in xs for y in [x,x^1]}
            assert len(pts)==6 and all(0<=x<q*q and power(x,d)^power(x^1,d)==o for x in pts)
            assert (s,t) not in actual
            actual.add((s,t))
    assert actual==survivors-set(standard),survivors-set(standard)-actual
    return dict(base=base,slice_survivors=len(survivors),additional_six_input_exclusions=len(actual),
                retained=[dict(torus=k[1],families=v) for k,v in sorted(standard.items())],
                normalized_torus_classes=2796202,first_sieve_exclusions=2796202-len(survivors),
                verified_original_input_values=6*len(actual))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('survivor_csv');p.add_argument('witness_csv')
    a=p.parse_args()
    print(json.dumps(check(a.survivor_csv,a.witness_csv),indent=2))
