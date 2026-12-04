from complete import *
import hashlib
ROOT=D0.parent
def prove(source):
    abc=source['abc'];xs=tuple(source['x']);n0,u0,v0=map(F,[source['n'],source['u'],source['v']]);sgn=1 if v0>0 else -1
    n0,u0,v=sgn*n0,sgn*u0,sgn*v0;delta=4/v
    for x,sign in zip(xs,source['signs']):
        y=n0+u0*x+v*x*x
        assert y*y==prod(1+a*x for a in abc) and (y>0)==(sgn*sign>0)
    joins=[]
    for r,s in combinations(xs,2):
        t,u=(x for x in xs if x!=r and x!=s);l=r+s;R=r*s;T=t+u;P=t*u
        # Q_2=2v(x−r)(x−s)−Q_1. Its other roots' product follows from
        # the constant term of Q_2²−F and its sum from the cubic term.
        n2=2*v*R-n0;u2=-2*v*l-u0;C=prod(abc)
        Q=(n2*n2-1)/(v*v*R);U=C/(v*v)-2*u2/v-l
        assert Q==4*R+P-delta*n0 and U==T+4*l+delta*u0
        d=U*U-4*Q
        rational_square=d>=0 and isqrt(d.numerator)**2==d.numerator and isqrt(d.denominator)**2==d.denominator
        r2=None
        if U.denominator==Q.denominator==1 and d>=0 and d.denominator==1 and isqrt(d.numerator)**2==d:
            rr=(U-isqrt(d.numerator))/2;ss=U-rr
            if rr.denominator==ss.denominator==1:r2=[int(rr),int(ss)]
        joins.append(dict(shared=[r,s],Q=str(Q),U=str(U),discriminant=str(d),rational_square_discriminant=rational_square,integer_pair=r2,
                          valid_positive_distinct_six=r2 is not None and min(r2)>0 and len(set(xs)|set(r2))==6))
    return dict(abc=abc,quartet=xs,v_abs=str(v),delta=str(delta),same_model_joins=joins)
if __name__=='__main__':
    source=ROOT/'paired-parabolas-controls/free-intercept-fibers.json'
    obj=json.loads(source.read_text())['fibers']
    results=[];cnt=Counter()
    for row in obj:
        base=prove(row);q=run(0,[tuple(row['x'])])
        cnt.update(q['counts']);base['all_candidate_model_sweep']=q;results.append(base)
    # Known cubic, two remaining roots forced but nonintegral.
    chk=next(j for j in results[0]['same_model_joins'] if j['shared']==[1,8])
    assert (chk['Q'],chk['U'],chk['discriminant'])==('528','193','35137')
    packet=dict(source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),source_count=len(obj),total_counts=dict(cnt),cases=results)
    (D0/'nine-seeds.json').write_text(json.dumps(packet,indent=2)+'\n')
    print(cnt,[z['same_model_joins'][0]['valid_positive_distinct_six'] for z in results])
