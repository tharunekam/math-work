"""Normalize the five marked rational branch-split Huff models in Choudhry Table 1."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd,lcm,prod
from pathlib import Path
import json,sys
from sympy import factorint
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'isogeny-transport'))
from transport import square,rubinstein,orbit
sys.path.insert(0,str(D.parent/'independent-route'))
from gcd_cliques import compute

TABLE=[
    ('1247290/164019249','692/4269'),('29393/19784704','8/139'),
    ('-1109295/19784704','-8/139'),('146965/60492','-97/1704'),
    ('-49378329/518700625','-1009/9110'),('-25340042/164019249','-692/4269'),
    ('-119821782951/5836960000000','-5059/19100'),('300817/120984','97/1704'),
    ('16143217/1037401250','1009/9110'),('34781257049/5836960000000','5059/19100')]

PARAMETERS=[(45,34,27),(96,115,40),(50,163,40),(219,350,15),(350,318,105),(153,540,85),(175,681,30)]
def recover(n1,n2,n3):
    m,n=F(n1,n3),F(n2,n3)
    B=-6*m*m*n+4*m*n*n+32*m-18*n
    Z=12*m*m*n-12*m*n*n+96*m-36*n
    T=-m*m*n*n+40*m*m-15*n*n+24
    b=B/Z
    return ((T/Z)**2-(b-1)**2)/4,b

def run(a,b):
    roots=sorted([2*b,-2*b,2*b-4*a])
    points=set(roots)
    initial=set()
    marks=[]
    for x in range(1,6):
        d=b*b*x**4+(4*a-2*b)*x*x+1
        z=square(d)
        if z is None:
            return dict(abc=None,failed_displayed_x=x,d=str(d))
        uv=[]
        for sign in (-1,1):
            zz=sign*z
            huffy=(b*x*x-1+zz)/(2*a*x)
            assert x*(a*huffy*huffy-1)==huffy*(b*x*x-1)
            S=(1+zz)/(x*x)
            X,Y=2*S,2*x*(S*S-b*b)
            assert Y*Y==prod(X-r for r in roots)
            uv.append([str(X),str(Y)])
            initial.add(X)
            points.update(p[0] for p in orbit((X,Y),roots) if p)
        marks.append(dict(huff_x=x,z_abs=str(z),weierstrass_points=uv))
    for x in points:assert square(prod(x-r for r in roots)) is not None
    rr=rubinstein(roots)
    # Negative j-valuation guarantees bad reduction for every twist. Its
    # prime divides every conductor in the same rational-j class.
    j=F(rr['j']);bad=[int(p) for p in factorint(j.denominator)]
    lower=prod(bad)
    c=compute([],points,roots=roots,minimum=2)
    return dict(a=str(a),b=str(b),j=str(j),roots=list(map(str,roots)),direct=marks,
                distinct_direct_x=len(initial),torsion_closed_x=list(map(str,sorted(points))),
                rubinstein_j_matches=rr['same_j'],rubinstein_files=rr['rows'],
                nonintegral_j_primes=bad,conductor_lower_bound=lower,cremona_excluded=lower>=500000,
                normalization=c)

if __name__=='__main__':
    rows=[];seen={}
    recovered=[recover(*ns) for ns in PARAMETERS]
    for base in [3,4,6]:
        a,b=recovered[base];recovered.append((a-b,-b))
    for i,ab in enumerate(TABLE,1):
        a,b=recovered[i-1]
        spelled=tuple(map(F,ab))
        assert (spelled==(a,b))==(i not in (7,10))
        source=dict(table=i,extracted_parameters=ab,verified_parameters=list(map(str,(a,b))),recovered_equation18=True)
        if (a,b)!=spelled:
            source['failed_extracted_x1_discriminant']=str(spelled[1]**2+4*spelled[0]-2*spelled[1]+1)
        k=(b*b,4*a-2*b)
        if k in seen:
            rows.append(dict(**source,quartic_duplicate_of=seen[k]))
            continue
        seen[k]=i
        row=run(a,b);row.update(source);rows.append(row)
        if 'roots' in row:
            print(i, row['roots'],row['conductor_lower_bound'],len(row['rubinstein_j_matches']),len(row['torsion_closed_x']),[(c['edges'],len(c['found']))for c in row['normalization']['charts']])
        else:print('FAILED',row)
    (D/'huff.json').write_text(json.dumps(rows,indent=2)+'\n')
