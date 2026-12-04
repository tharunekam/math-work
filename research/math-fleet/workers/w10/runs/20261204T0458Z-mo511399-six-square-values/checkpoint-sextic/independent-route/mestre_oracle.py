"""Independent brute-force exact check of the small signed-cubic sextuple search."""
from fractions import Fraction as F
import itertools,json,math,re,subprocess,sys
def mul(p,q):
    out=[0]*(len(p)+len(q)-1)
    for i,u in enumerate(p):
        for j,v in enumerate(q):out[i+j]+=u*v
    return out
def val(p,x):return sum(u*x**i for i,u in enumerate(p))
def rsqrt(x):
    if x<0:return None
    t=F(math.isqrt(x.numerator),math.isqrt(x.denominator))
    return t if t*t==x else None
def oracle(n,amax):
    counts=[0]*6
    for a in range(1,amax+1):
        for xs in itertools.combinations(range(1,n+1),6):
            p=math.prod(a*x+1 for x in xs)
            if math.isqrt(p)**2!=p: continue
            counts[0]+=1
            poly=[1]
            for x in xs:poly=mul(poly,[-x,1])
            j=[F(0),F(0),F(poly[5],2),F(1)]
            j[1]=(poly[4]-j[2]**2)/2
            t=-F(1,a)
            anchored=rsqrt(val(poly,t))
            assert anchored is not None
            for sign in [-1,1]:
                q=j[:];q[0]=sign*anchored-val(j,t)
                f=[u-v for u,v in zip(mul(q,q),poly)]
                assert f[4:]==[0,0,0] and val(f,t)==0
                counts[1]+=1
                for x in xs:assert val(f,x)==val(q,x)**2
                if f[0]<=0:continue
                counts[2]+=1
                if rsqrt(f[0]) is None: continue
                counts[3]+=1
                sm=f[1]/f[0]-a;bc=f[3]/(a*f[0])
                if sm<=2*a+2 or sm.denominator!=1 or bc<=0 or bc.denominator!=1:continue
                counts[4]+=1
                z=rsqrt(sm*sm-4*bc)
                if z is None or z==0:continue
                b,c=(sm-z)/2,(sm+z)/2
                if min(b,c)<=a or b.denominator!=1 or c.denominator!=1:continue
                assert all(rsqrt(F(math.prod(k*x+1 for k in (a,b,c)))) for x in xs)
                counts[5]+=1
    return counts
if __name__=='__main__':
    fields=['sextuples','signed_sections','positive_K2','square_positive_K2','integer_bc_sum_product_after_order','exact_answers']
    expected=oracle(20,4)
    line=subprocess.run([sys.argv[1],'20','1','4'],capture_output=True,text=True,check=True).stderr
    observed=[int(re.search(' '+k+r'=(\d+)',line).group(1)) for k in fields]
    assert expected==observed,(expected,observed)
    print(json.dumps({'scope':{'x':[1,20],'smallest_a':[1,4]},'oracle':'Direct six-subsets and exact rational polynomial expansion; all six point identities checked on each signed section.','fields':dict(zip(fields,observed))},indent=2))
