import itertools,json,math,zipfile
from pathlib import Path
from fractions import Fraction as F

def root(value):
    if value<0:return None
    a,b=math.isqrt(value.numerator),math.isqrt(value.denominator)
    return F(a,b) if a*a==value.numerator and b*b==value.denominator else None

raw=Path('rstation-types60.json').read_bytes()
records=json.loads(raw)
assert len(records)==60
seen=set()
metadata=[]
checks=0
with open('rstation-almost-input.tsv','w') as target:
    for source_id,record in enumerate(records):
        seven=tuple(sorted(map(F,record['entries'].split())))
        assert len(seven)==len(set(seven))==7 and all(seven)
        reflected=tuple(sorted(-x for x in seven))
        canonical=min(seven,reflected)
        assert canonical not in seen
        seen.add(canonical)
        bad=[]
        for i,j in itertools.combinations(range(7),2):
            if root(seven[i]*seven[j]+1) is None:bad.append((i,j))
            checks+=1
        assert len(bad)==1
        usable=[i for i in range(7) if i not in bad[0]]
        for idx in itertools.combinations(usable,3):
            a,b,c=[seven[i] for i in idx]
            es=sorted((-a*b,-a*c,-b*c))
            delta=math.lcm(*(x.denominator for x in es))
            p,q=delta**2*(es[1]-es[0]),delta**2*(es[2]-es[0])
            assert p.denominator==q.denominator==1 and 0<p<q
            values=[len(metadata),int(p),int(q),6]
            source_x=[F(0)]+[seven[i] for i in range(7) if i not in idx]
            points=[]
            for x in source_x:
                y=root((1+a*x)*(1+b*x)*(1+c*x))
                assert y is not None
                points.append((delta**2*(a*b*c*x-es[0]),delta**3*a*b*c*y))
            points.append((delta**2*(1-es[0]),delta**3*root((1+a*b)*(1+a*c)*(1+b*c))))
            for X,Y in points:
                z=math.isqrt(X.denominator)
                assert z*z==X.denominator
                yy=Y*z**3
                assert yy.denominator==1
                assert yy**2==X.numerator*(X.numerator-p*z*z)*(X.numerator-q*z*z)
                values.extend((X.numerator,int(yy),z))
            target.write(' '.join(map(str,values))+'\n')
            metadata.append({'source':source_id,'indices':idx,'coefficients':list(map(str,(a,b,c)))})
Path('rstation-almost-metadata.json').write_text(json.dumps(metadata,separators=(',',':'))+'\n')
print({'almost_septuples':len(records),'pair_checks':checks,'curves':len(metadata),'points_per_curve':6},flush=True)
