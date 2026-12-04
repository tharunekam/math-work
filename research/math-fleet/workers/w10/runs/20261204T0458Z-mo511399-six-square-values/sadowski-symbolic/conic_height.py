"""Certified finite-height checks after the two-chart homogeneous denominator bound."""
import json,math,sys
from pathlib import Path
from fractions import Fraction
import sympy as S
import norm_sections as ns

v=S.Symbol('v')
def ceilroot(x,n):
    r,exact=S.integer_nthroot(x,n);return int(r)+(not exact)
def bound(row):
    q=S.Poly(S.sympify(row['denominator']),v,domain=S.ZZ);h=S.Poly(v*v-33,v);e=0
    while q.rem(h).is_zero:q=q.exquo(h);e+=1
    d0=row['common_degree']-2*e
    if d0<=0:return {'resolved':False,'reason':'no remaining positive homogeneous degree'}
    rem=q.rem(h);A=int(rem.nth(1));B=int(rem.nth(0));J=abs(B)+6*abs(A);assert J>0 and B*B-33*A*A!=0
    K=sum(i*abs(int(c))*6**(i-1) for (i,),c in q.as_dict().items() if i)
    L=int(row['necessary_homogeneous_denominator_bound'])
    threshold=ceilroot(52*K*J,2);height=ceilroot(2*J*L,d0)
    limit=max(7,threshold,height)
    return {'resolved':True,'removed_norm_power':e,'remaining_homogeneous_degree':d0,'remaining_polynomial':str(q.as_expr()),
            'remainder_A':str(A),'remainder_B':str(B),'J':str(J),'derivative_K':str(K),
            'closeness_threshold':str(threshold),'resultant_height_bound':str(height),'denominator_height_bound':str(limit),
            'positive_t_bound':str(4+1012*limit*limit)}

def homog(poly,M,N,d):
    return sum(int(c)*M**i*N**(d-i) for (i,),c in poly.as_dict().items())

def primitive_pell_pairs(limit):
    """Complete for |M²-33N²| a divisor of128, N>0, gcd(M,N)=1.

    After multiplying by inverse 23+4sqrt33 until leaving the positive
    quadrant, a positive-norm representative has N<=4sqrt128<46, and
    a negative-norm representative has N<=23sqrt(128/33)<46.
    We enumerate all primitive representatives with 0<=N<=46 (a safe
    overcount), then generate the positive unit orbits. Both M signs are
    supplied to the coordinate parametrization.
    """
    seeds=[];pairs=set()
    for e in range(8):
        for sign in (1,-1):
            H=sign*(1<<e)
            for N in range(47):
                val=33*N*N+H
                if val<0:continue
                M=math.isqrt(val)
                if M*M!=val or math.gcd(M,N)!=1:continue
                seeds.append((M,N,H))
                while N<=limit:
                    if N:
                        pairs.add((M,N));pairs.add((-M,N))
                    M,N=23*M+132*N,4*M+23*N
    return sorted(pairs,key=lambda p:(p[1],p[0])),seeds

def record_value(tt,ss,x):
    if x.denominator!=1 or x<=0:return None
    xi=int(x);b=12*tt+7;c=12*tt*tt+19*tt+8
    val=(xi+1)*(b*xi+1)*(c*xi+1);y=math.isqrt(val);assert y*y==val
    s=abs(ss);known={tt,4*tt+1,(21*tt+13+3*s)//2,(21*tt+13-3*s)//2,(16*tt*tt+20*tt+5)*(144*tt**3+276*tt*tt+157*tt+24)}
    return {'t':str(tt),'s':str(ss),'x':str(xi),'y':str(y),'new_witness':xi not in known}

if __name__=='__main__':
    root=Path(__file__).resolve().parent;rows=json.loads((root/'conic-sections.json').read_text());old=json.loads((root/'width3-sections.json').read_text())
    bounds={key:bound(row) for key,row in rows.items()};maxheight=max(int(b['denominator_height_bound']) for b in bounds.values() if b['resolved'])
    pairs,seeds=primitive_pell_pairs(maxheight);special=[]
    for M,N in pairs:
        H=M*M-33*N*N;tn=4*M*M-54*M*N+178*N*N;sn=-27*M*M+310*M*N-891*N*N
        assert H and 128%abs(H)==0 and math.gcd(M,N)==1
        if tn%H or sn%H:continue
        tt,ss=tn//H,sn//H
        if tt<1:continue
        assert ss*ss==33*tt*tt+46*tt+17
        special.append((M,N,tt,ss))
    records={}
    for key,row in rows.items():
        b=bounds[key]
        if not b['resolved']:records[key]=b;continue
        n=S.Poly(S.sympify(row['numerator']),v);q=S.Poly(S.sympify(row['denominator']),v);d=row['common_degree'];limit=int(b['denominator_height_bound']);values=[];checked=0;poles=[]
        for M,N,tt,ss in special:
            if N>limit:continue
            fn=homog(n,M,N,d);fq=homog(q,M,N,d);checked+=1
            if fq==0:
                assert fn!=0;poles.append({'M':str(M),'N':str(N),'t':str(tt),'s':str(ss)});continue
            x=Fraction(fn,fq);hit=record_value(tt,ss,x)
            if hit:values.append(hit)
        # v=infinity is the other basepoint (t,s)=(4,-27).
        if q.degree()==d:
            value=Fraction(int(n.nth(d)),int(q.nth(d)));hit=record_value(4,-27,value)
            if hit:values.append(hit)
        else:poles.append({'parameter':'infinity','t':'4','s':'-27'})
        # The tangent parameter155/27 represents (4,+27) and is already
        # in the finite orbit enumeration if within the certified height.
        # Check it directly too, retaining duplicate-free witness records.
        fn=homog(n,155,27,d);fq=homog(q,155,27,d)
        if fq:
            hit=record_value(4,27,Fraction(fn,fq))
            if hit:values.append(hit)
        else:
            assert fn;poles.append({'parameter':'155/27','t':'4','s':'27'})
        values=[dict(t=t,s=s,x=x,y=y,new_witness=new) for t,s,x,y,new in sorted({(r['t'],r['s'],r['x'],r['y'],r['new_witness']) for r in values})]
        records[key]={**b,'checked_integral_parameter_pairs':checked,'positive_integer_outputs':values,'poles':poles}
        print(key,'height_bits',limit.bit_length(),'checked',checked,'positive',len(values),'new',sum(r['new_witness'] for r in values),flush=True)
    result={'method':'homogeneous two-chart resultant divisibility, explicit interval bound, complete reduced Pell norm enumeration',
            'seeds':[list(x) for x in seeds],'primitive_signed_slope_count':len(pairs),'integral_parameter_pairs':len(special),
            'max_denominator_height':str(maxheight),'records':records,'original_problem_solved':False}
    Path(sys.argv[1]).write_text(json.dumps(result,indent=2)+'\n')
