"""Independent all-policy replay using three integer evaluations and Bernstein controls."""
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path
from uniform_vega import adjacent


V=tuple(range(13))
cycle={0,5,6,7,8}
neighbors=[sum(1<<v for v in V if adjacent(2,i,v)) for i in V]
pieces=[(Q(0),Q(13,18),(338,-416,328)),(Q(13,18),Q(1),(0,260,40))]


def capacity(t):
    return [26-16*t if i in cycle else 10*t for i in V]


def totals(weights):
    masses=[0]*8192
    costs=[0]*8192
    for mask in range(1,8192):
        bit=mask&-mask
        i=bit.bit_length()-1
        rest=mask^bit
        masses[mask]=masses[rest]+weights[i]
        costs[mask]=costs[rest]+weights[i]*masses[rest&neighbors[i]]
    return masses,costs


def interval(y0,y1,z0,z1):
    lower=[Q(0)]
    upper=[Q(1)]
    for v0,v1 in ((y0,y1),(z0,z1)):
        slope=v1-v0
        if slope:
            (lower if slope>0 else upper).append(Q(-v0,slope))
        elif v0<0:
            return None
    l,h=max(lower),min(upper)
    return (l,h) if l<=h else None


def controls(poly,l,h):
    a,b,c=poly
    p,q=l.numerator,l.denominator
    r,s=h.numerator,h.denominator
    return (a*q*q+b*p*q+c*p*p,
            2*a*q*s+b*(p*s+r*q)+2*c*p*r,
            a*s*s+b*r*s+c*r*r)


def verify(out):
    w=[capacity(t) for t in (-1,0,1)]
    maps=[totals(x) for x in w]
    records={}
    checked=set()
    for z in V:
        allowed=((1<<13)-1)^(1<<z)
        mask=allowed
        while True:
            ys=[]
            es=[]
            for ms,fs in maps:
                amount=65-ms[mask]
                ys.append(amount)
                es.append(fs[mask]+amount*ms[mask&neighbors[z]])
            minus,zero,one=es
            assert (one-minus)%2==0 and (one+minus)%2==0
            poly=(zero,(one-minus)//2,(one+minus)//2-zero)
            I=interval(ys[1],ys[2],w[1][z]-ys[1],w[2][z]-ys[2])
            records[mask,z]=[mask,z,None if I is None else list(map(str,I)),poly]
            if I is not None:
                checked.add((I,poly))
            if mask==0:
                break
            mask=(mask-1)&allowed
    h=sha256()
    for key in sorted(records):
        h.update((json.dumps(records[key],separators=(',',':'))+'\n').encode())
    assert h.hexdigest()=='1a989d562701265f31e485a962c1c01c69b0a7cb251043676366b5eae0195422'
    rows=[]
    for I,poly in sorted(checked):
        for idx,(l0,h0,target) in enumerate(pieces):
            l,h1=max(I[0],l0),min(I[1],h0)
            if h1<l:
                continue
            delta=tuple(x-y for x,y in zip(poly,target))
            left,middle,right=controls(delta,l,h1)
            assert min(left,middle,right)>=0
            rows.append((idx,*poly,l.numerator,l.denominator,h1.numerator,h1.denominator,left,middle,right))
    assert len(rows)==2594 and len(checked)==1597
    raw=''.join(' '.join(map(str,row))+'\n' for row in rows).encode()
    out.write_bytes(raw)
    return {'policies':len(records),'independent_policy_hash':h.hexdigest(),'distinct_signed_quadratics_and_domains':len(checked),
            'closed_interval_rows':len(rows),'coefficient_inequalities':len(rows)*3,
            'negative_integer_controls':0,'zero_mixed_controls':sum(r[-2]==0 for r in rows),
            'integer_table_bytes':len(raw),'integer_table_sha256':sha256(raw).hexdigest(),
            'table_columns':['piece','a','b','c','lower_num','lower_den','upper_num','upper_den',
                             'left_cleared','twice_mixed_cleared','right_cleared']}


if __name__=='__main__':
    print(json.dumps(verify(Path(__file__).with_name('ray-bernstein-table.txt')),indent=2))
