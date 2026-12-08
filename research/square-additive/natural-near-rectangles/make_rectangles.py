"""Recover natural 24-of-25 certificates from the mixed-core transpose records."""
from fractions import Fraction as F
from math import gcd,isqrt,lcm
from pathlib import Path
import argparse,hashlib,json

def sqrtq(x):
    if x<0:return None
    a,b=isqrt(x.numerator),isqrt(x.denominator)
    return F(a,b) if a*a==x.numerator and b*b==x.denominator else None

def certificate(rows,cols):
    roots=[[sqrtq(a+b) for b in cols] for a in rows]
    holes=[(i,j) for i in range(5) for j in range(5) if roots[i][j] is None]
    assert len(holes)==1
    if min(rows)+min(cols)<0:return None
    den=lcm(*(x.denominator for x in rows+cols),*(x.denominator for row in roots for x in row if x is not None))
    # All scaled label differences and cells are integral; minimize the common square scaling.
    integers=[int((x-min(rows))*den**2) for x in rows]+[int((x+min(rows))*den**2) for x in cols]
    p=2;g=gcd(*integers);scale=1
    while p*p<=g:
        while g%(p*p)==0:g//=p*p;scale*=p
        if g%p==0:g//=p
        p=3 if p==2 else p+2
    r,c=sorted(x//scale**2 for x in integers[:5]),sorted(x//scale**2 for x in integers[5:])
    assert len(set(r))==len(set(c))==5
    f=[[isqrt(x+y) for y in c] for x in r]
    h=[(i,j) for i,x in enumerate(r) for j,y in enumerate(c) if f[i][j]**2!=x+y]
    assert len(h)==1
    return [r,c,f,*h[0]]

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--seeds',type=Path,nargs=2,required=True)
    p.add_argument('--records',type=Path,required=True);p.add_argument('--out',type=Path,required=True)
    p.add_argument('--header',type=Path,required=True)
    a=p.parse_args();raw=[f.read_bytes() for f in a.seeds];seeds=list(map(json.loads,raw))
    d=json.loads(a.records.read_bytes());assert d['source_sha256']==[hashlib.sha256(b).hexdigest() for b in raw]
    marks=set()
    for v in d['results']:
        k,i=v['band'],v['seed'];old=set(map(F,seeds[k][i][2]['original_four_offsets']))
        for x in set(map(F,v['rows']))-old:marks.add((k,i,x))
    assert len(marks)==d['distinct_four_hits']
    certs=[];excluded=[]
    for k,i,x in sorted(marks):
        source=seeds[k][i][2]
        r=certificate([*map(F,source['original_four_offsets']),x],list(map(F,source['original_five_labels'])))
        if r is None:excluded.append([k,i,str(x)]);continue
        certs.append(dict(band=k,seed=i,extra=str(x),data=r))
    assert len({json.dumps(z['data']) for z in certs})==len(certs)
    text=[a.header.read_text()]
    for i,e in enumerate(certs):
        r,c,f,hi,hj=e['data'];name=f'grid{i:03d}'
        text.extend([f'def {name} : NearGrid := ⟨{r}, {c}, {f}, {hi}, {hj}⟩',
           f'theorem {name}_verified : Certified {name} := by decide',''])
    text.extend(['end SquareAdditiveCertificates',''])
    a.out.mkdir(exist_ok=True)
    (a.out/'AsymmetricNearRectangles.lean').write_text('\n'.join(text))
    (a.out/'rectangle-index.json').write_text(json.dumps(dict(source_sha256=d['source_sha256'],certificates=certs,
            negative_missing_cell=excluded),separators=(',',':'))+'\n')
    print(len(certs),'natural certificates;',len(excluded),'negative missing cells')
if __name__=='__main__':main()
