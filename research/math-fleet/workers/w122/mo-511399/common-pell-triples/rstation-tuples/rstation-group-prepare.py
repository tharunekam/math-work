import csv,json,math,sys
from pathlib import Path
from fractions import Fraction as F

def square_root(value):
    assert value >= 0
    a,b=math.isqrt(value.numerator),math.isqrt(value.denominator)
    assert a*a==value.numerator and b*b==value.denominator
    return F(a,b)

tuples=[tuple(sorted(F(x) for x in row['entries'].split())) for row in csv.DictReader(Path('rstation-P41-sextuples.csv').read_text().splitlines())]
count=points=0
with open('rstation-expanded-curves.jsonl') as source,open('rstation-group-input.tsv','w') as target:
    for line in source:
        row=json.loads(line)
        ratio,scale=F(row['p']),F(row['scale'])
        delta=math.lcm(scale.denominator,(scale*ratio).denominator)
        p,q=delta*delta*scale*ratio,delta*delta*scale
        assert p.denominator==q.denominator==1 and 0<p<q
        tid,idx=row['sources'][0]
        a,b,c=[tuples[tid][i] for i in idx]
        roots=sorted((-a*b,-a*c,-b*c))
        local_scale=roots[2]-roots[0]
        conversion=square_root(local_scale/scale)
        old_zero=((-roots[0])/local_scale,a*b*c/(local_scale*conversion))
        known={F(x):F(y) for x,y in row['points']}
        assert old_zero[0] in known and known[old_zero[0]]**2==old_zero[1]**2
        ordered=[old_zero]+[(x,y) for x,y in sorted(known.items()) if x!=old_zero[0]]
        values=[count,int(p),int(q),len(ordered)]
        for x,y in ordered:
            X,Y=delta*delta*scale*x,delta**3*scale*y
            z=math.isqrt(X.denominator)
            assert z*z==X.denominator
            yy=Y*z**3
            assert yy.denominator==1
            xx=X.numerator
            assert int(yy)**2==xx*(xx-int(p)*z*z)*(xx-int(q)*z*z)
            values.extend((xx,int(yy),z))
        target.write(' '.join(map(str,values))+'\n')
        count+=1
        points+=len(ordered)
print(json.dumps({'curves':count,'points':points}),flush=True)
