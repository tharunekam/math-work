"""Search exact third intersections of rational secants of sum(X^3-X)=N."""
import itertools
import json
import math
from pathlib import Path

def normalize(p):
    divisor=math.gcd(*p)
    if not divisor:
        return None
    s=1 if (p[3] or next(x for x in p if x))>0 else -1
    return tuple(x//divisor*s for x in p)

def orbit(p):
    return tuple(sorted(p[:3]))+(p[3],)

def equation(p,n):
    return sum(x**3 for x in p[:3])-p[3]**2*sum(p[:3])-n*p[3]**3

def polarized(p,q,n):
    d,h=p[3],q[3]
    return sum(3*x*x*y for x,y in zip(p[:3],q[:3]))-d*d*sum(q[:3])-2*d*h*sum(p[:3])-3*n*d*d*h

def third(p,q,n):
    a=polarized(p,q,n)
    b=polarized(q,p,n)
    return normalize(tuple(b*x-a*y for x,y in zip(p,q)))

def variants(p):
    return sorted({tuple(a)+(p[3],) for a in itertools.permutations(p[:3])})

def odd_integer(p):
    return p[3]==1 and all(x%2 for x in p[:3])

def control():
    p=(-3,2,6,1);target=(-5,-3,7,1)
    for a in variants(p):
        mid=third(a,target,192)
        if mid and mid!=a and mid!=target and equation(mid,192)==0 and third(a,mid,192)==target:
            return {'first':a,'second':mid,'recovered':target}
    raise ValueError('missing exact positive secant control')

def seed_data():
    fixed=Path(__file__).resolve().parent.parent/'primitive-ratio-flex'/'rational-controls.json'
    out={(-72,-67,96,1),(-2297,-250,2298,1)}
    for c in json.loads(fixed.read_text()):
        x,y,z=c['P']
        out.add(normalize((c['u']*x,c['v']*x,-y,z)))
    out={orbit(p) for p in out}
    out.add((-1,0,1,0))
    assert all(equation(p,210768)==0 for p in out)
    return out

def generate(seed,width):
    points=sorted(seed,key=lambda p:(p[3],max(map(abs,p)),p))[:width]
    images=[variants(p) for p in points]
    integral=set();new=set();checked=0
    for i,p in enumerate(points):
        for j in range(i,len(points)):
            for q in images[j]:
                if p==q:continue
                checked+=1
                result=third(p,q,210768)
                if not result:continue
                result=orbit(result)
                assert equation(result,210768)==0
                if result[3]==1:integral.add(result)
                if result[3] and result not in seed:
                    new.add(result)
        # Keep exact low-denominator candidates for the next pass. All outputs are tested first.
        if len(new)>18000:
            new=set(sorted(new,key=lambda z:(z[3],max(map(abs,z)),z))[:6000])
    return new,dict(selected=len(points),exact_secants=checked,integral=sorted(integral),
                    all_odd=[p for p in sorted(integral) if odd_integer(p)])

if __name__=='__main__':
    initial=seed_data()
    pool=initial.copy();record={'positive_control':control(),'seed_orbits':len(initial),'rounds':[]}
    for width in (len(initial),384,900):
        next_pool,row=generate(pool,width)
        record['rounds'].append(row);pool.update(next_pool)
        print(json.dumps(record),flush=True)
        if row['all_odd']:break
