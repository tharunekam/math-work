"""Independent exact Bernstein and resultant checks, with local parameter bounds."""
import json,itertools,math
from pathlib import Path
import sympy as s
from specialization import D,t,rs,charts,integer,bernstein,ceilroot
def split(poly,degree):
    coeff=bernstein(poly,degree);arr=[coeff]
    for _ in range(8):
        rows=[]
        for row in arr:
            n=len(row);mid=[]
            # Evaluating the Bernstein restriction on each half directly using
            # binomial weights, independent of the de Casteljau recurrence.
            left=[sum(s.binomial(i,j)*row[j] for j in range(i+1))/2**i for i in range(n)]
            right=[sum(s.binomial(n-i-1,j)*row[i+j] for j in range(n-i))/2**(n-i-1) for i in range(n)]
            rows.extend((left,right))
        arr=rows
    return [(min(x),max(x)) for x in arr]
def abslower(iv):return max(0,iv[0],-iv[1])
def certificate(a,b,e,resultant):
    # Solve in the monomial basis for homogeneous Bezout identities yielding
    # both endpoint monomials times integer R.
    cols=[]
    for f in (a,b):
        for j in range(e):cols.append([f.nth(i-j) if i>=j else 0 for i in range(2*e)])
    mat=s.Matrix(cols).T
    assert abs(mat.det())==resultant
    for index in (0,2*e-1):
        v=s.zeros(2*e,1);v[index]=resultant
        w=mat.inv()*v
        assert all(i.is_Integer for i in w) and mat*w==v
def run():
    ref=json.loads((D/'specialization.json').read_text())
    diff_ranges={};cache={}
    def get(p,d):
        key=(tuple(p.all_coeffs()),d)
        if key not in cache:cache[key]=split(p,d)
        return cache[key]
    for a,b in itertools.combinations(range(3),2):diff_ranges[a,b]=get(rs[a]-rs[b],4)
    width=[max(abslower(v[i])for v in diff_ranges.values())for i in range(256)]
    assert min(width)==s.Rational(ref['uniform_spread_lower'])
    tight={};maxbound=0
    for rr in ref['rows']:
        i,j=rr['point1_translate'],rr['point2_translate'];a,b=integer(charts[i][0]),integer(charts[j][1])
        for k,r in enumerate(rs):
            solved=rr['branches'][k];common=s.gcd(a-r,b-r)
            aa=(a-r).exquo(common);bb=(b-r).exquo(common)
            e=solved['remaining_degree'];d=4-e;resultant=solved['resultant']
            certificate(aa,bb,e,resultant)
            cr=get(common,d);other=[get(z-r,4) for z in rs if z!=r]
            lhs=[get(p-z,4) for z in rs for p in (a,b)]
            bounds=[]
            for u in range(256):
                if any(q[u][1]<0 for q in other) or any(q[u][1]<=0 for q in lhs):
                    bounds.append(0);continue
                h=max(map(abs,cr[u]));bounds.append(int(ceilroot(resultant*h/width[u],e)))
            tight[i,j,k]=bounds;maxbound=max(maxbound,max(bounds))
    print('local bound',maxbound,flush=True)
    polys=[*rs,*[integer(x)for ch in charts for x in ch]]
    coeffs=[[int(v.nth(i)) for i in range(5)] for v in polys]
    counts=[0]*5;candidates=[]
    for p in range(math.isqrt(maxbound)+1):
        for q in range(1,math.isqrt(maxbound-p*p)+1):
            if math.gcd(p,q)!=1:continue
            counts[0]+=1;P=p*p;Q=q*q;h=P+Q;u=min(255,256*P//h)
            if not any(B[u]>=h for B in tight.values()):continue
            counts[1]+=1
            monom=[P**j*Q**(4-j)for j in range(5)]
            values=[sum(c*m for c,m in zip(row,monom))for row in coeffs];roots=values[:3]
            if len(set(roots))<3:continue
            k=roots.index(min(roots));rs0=sorted(roots);lo,mi,hi=rs0
            for i,j in itertools.product(range(4),repeat=2):
                if h>tight[i,j,k][u]:continue
                a,b=values[3+2*i],values[4+2*j]
                if min(a,b)<=hi or a==b:continue
                counts[2]+=1
                if math.gcd(a-lo,b-lo)<=hi-lo:continue
                counts[3]+=1
                if math.gcd(a-mi,b-mi)<=hi-mi:continue
                counts[4]+=1;candidates.append([p,q,i,j])
    out=dict(verified_integer_bezout_identities=96,intervals=256,max_P_plus_Q=maxbound,
             counts={'primitive_pairs':counts[0],'interval_has_any_compatible_height':counts[1],'exterior_chart_pairs':counts[2],'first_gcd':counts[3],'second_gcd':counts[4]},
             candidates=candidates,per_chart_maximum_height={f'{i}_{j}':max(max(tight[i,j,k]) for k in range(3)) for i,j in itertools.product(range(4),repeat=2)})
    (D/'interval-audit.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out,flush=True)
if __name__=='__main__':run()
