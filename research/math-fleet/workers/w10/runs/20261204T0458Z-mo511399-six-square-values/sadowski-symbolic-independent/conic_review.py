"""Independent exact certificate for the formerly unresolved 23 Sadowski charts."""
import hashlib,json,math,sys
from pathlib import Path
from fractions import Fraction
from functools import cache
import sympy as S
root=Path(__file__).resolve().parent.parent
src=root/'sadowski-symbolic'
sys.path[:0]=[str(root/'checkpoint-residue/elliptic-search'),str(root/'elliptic-search')]
from cf_residue import residue_bounded
v,t=S.symbols('v t')
def read(n):return json.loads((src/n).read_text())
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def pv(a):return S.Poly(a,v,domain=S.ZZ)
def pt(a):return S.Poly(a,t,domain=S.ZZ)
def obj(sx):return S.sympify(sx,locals={'t':t,'v':v})
def ceil_root(n,d):
    if n<2:return n
    a,b=0,1<<((n.bit_length()+d-1)//d)
    while a+1<b:
        c=(a+b)//2
        if c**d>=n:b=c
        else:a=c
    return b
def binary_homogenize(p,x,y,d):
    return sum((c*x**i*y**(d-i) for (i,),c in p.as_dict().items()),0)
def reciproc(p,d):return pv(sum(c*v**(d-i) for (i,),c in p.as_dict().items()))
def bz(f,g,R):
    a,b,k=S.gcdex(f.to_field(),g.to_field())
    assert k.is_one and R*a*f+R*b*g==k*R
    assert all(x.q==1 for x in (R*a).all_coeffs()+(R*b).all_coeffs())
def norm_slope_pairs(L):
    # Independent positive-norm CF sieve, covering negative h by exchanging coordinates.
    ans=set()
    for j in range(8):
        h=2**j
        for m,n in residue_bounded(33,h,math.isqrt(33*L*L+h)):
            if n<=L and math.gcd(m,n)==1:ans.update([(m,n),(-m,n)])
        for u,m in residue_bounded(33,33*h,33*L):
            if u%33:continue
            n=u//33
            if n<=L and math.gcd(m,n)==1:ans.update([(m,n),(-m,n)])
    return ans
def via_parameters(L):
    # Independently enumerate original t via (33t+23)^2-33s^2=-32, then reduce slope.
    Tmax=4+1012*L*L
    hits=set()
    for seed in range(25):
        rad=33*seed*seed-32
        if rad<0:continue
        u,w=math.isqrt(rad),seed
        if u*u!=rad:continue
        while u<=33*Tmax+23:
            if u%33==23:
                T=(u-23)//33
                if T>=1:
                    for ss in (-w,w):
                        if T==4:
                            if ss==-27:continue
                            slope=Fraction(155,27)
                        else:slope=Fraction(ss-27,T-4)
                        if slope.denominator<=L:hits.add((slope.numerator,slope.denominator,T,ss))
            u,w=23*u+132*w,4*u+23*w
    return hits
@cache
def direct_points(T,ss):
    b=12*T+7;c=12*T*T+19*T+8;delta=b*c
    def normalize(x,y):
        X,Y=delta*Fraction(x),delta*Fraction(y)
        assert Y*Y==(X+b)*(X+c)*(X+delta)
        return (X,Y)
    P=normalize(0,1);Q=normalize(4*T+1,96*T**3+152*T*T+76*T+12)
    R=normalize(Fraction(21*T+13+3*ss,2),Fraction(972*T**3+2043*T*T+1458*T+351+(180*T*T+249*T+87)*ss,2))
    tors=[None,(-Fraction(delta),Fraction(0)),(-Fraction(c),Fraction(0)),(-Fraction(b),Fraction(0))]
    def add(A,B):
        if A is None:return B
        if B is None:return A
        X,Y=A;U,V=B
        if X==U and Y==-V:return None
        slope=(V-Y)/(U-X) if U!=X else (3*X*X+2*(delta+b+c)*X+delta*(1+b+c))/(2*Y)
        Z=slope*slope-(delta+b+c)-X-U
        return Z,slope*(X-Z)-Y
    def coord(vec,j):
        P0=tors[j]
        for mult,B in zip(vec,[P,Q,R]):
            for _ in range(abs(mult)):P0=add(P0,B if mult>0 else (B[0],-B[1]))
        return None if P0 is None else P0[0]/delta
    return coord
def main():
    old=read('width3-sections.json');cs=read('conic-sections.json');hr=read('conic-height-results.json');recs=hr['records']
    req={r['section'] for r in read('width3-integrality.json')['records'] if r['classification'].startswith('unresolved')}
    assert req==set(cs)==set(recs) and len(req)==23
    maxlim=int(hr['max_denominator_height']);pairs=norm_slope_pairs(maxlim)
    assert len(pairs)==hr['primitive_signed_slope_count']
    expected=set()
    for m,n in pairs:
        h=m*m-33*n*n
        T=4+Fraction(2*n*(155*n-27*m),h)
        ss=27+Fraction(m,n)*(T-4)
        if T.denominator==ss.denominator==1 and T>0:expected.add((m,n,int(T),int(ss)))
    assert expected==via_parameters(maxlim) and len(expected)==hr['integral_parameter_pairs']
    H=pv(v*v-33);tt=4*H+pv(310-54*v);ss=27*H+pv(v*(310-54*v))
    assert ss**2==33*tt**2+46*tt*H+17*H**2
    results={};group_count=0; distinct_compares=0;nbz=0;n_identity=0
    for key,r in cs.items():
        art=recs[key];f=pv(obj(r['numerator']));g=pv(obj(r['denominator']));d=max(f.degree(),g.degree());assert d==r['common_degree']
        oldrow=old[key]
        a,b,q=[pt(obj(oldrow[k])) for k in ['integer_A','integer_B','original_denominator']]
        top=max(a.degree(),b.degree()+1,q.degree());oa=binary_homogenize(a,tt,H,top)+ss*binary_homogenize(b,tt,H,top-1);oq=binary_homogenize(q,tt,H,top)
        assert oa*g==oq*f;n_identity+=1
        r0,r1=int(r['resultant_zero_chart']),int(r['resultant_infinity_chart']);bz(f,g,r0);bz(reciproc(f,d),reciproc(g,d),r1);nbz+=2
        L=math.lcm(r0,r1);assert L==int(r['necessary_homogeneous_denominator_bound'])
        e=0;x=g
        while True:
            candidate,rem=divmod(x,H)
            if not rem.is_zero:break
            x=candidate;e+=1
        degree=d-2*e;rem=x%H;A,B=int(rem.nth(1)),int(rem.nth(0));J=6*abs(A)+abs(B)
        assert degree>0 and B*B!=33*A*A and J>0
        K=sum(i*abs(int(c))*6**(i-1) for (i,),c in x.as_dict().items() if i)
        limit=max(7,ceil_root(52*K*J,2),ceil_root(2*J*L,degree))
        assert (e,degree,J,K,limit)==(art['removed_norm_power'],art['remaining_homogeneous_degree'],int(art['J']),int(art['derivative_K']),int(art['denominator_height_bound']))
        vec,tors=key.split(':');vec=list(map(int,vec.split(',')));tors=int(tors);ncase=0
        def compare(m,n,T,ss0):
            nonlocal group_count
            qv=int(binary_homogenize(g,m,n,d));fv=int(binary_homogenize(f,m,n,d));value=Fraction(fv,qv) if qv else None
            actual=direct_points(T,ss0)(vec,tors)
            assert value==actual,(key,m,n,T,ss0)
            assert value is not None and (value<=0 or value.denominator>1),(key,m,n,T,ss0)
            group_count+=1
        for m,n,T,s0 in sorted(expected):
            if n>limit:continue
            compare(m,n,T,s0);ncase+=1
        assert ncase==art['checked_integral_parameter_pairs'] and art['positive_integer_outputs']==art['poles']==[]
        assert (155,27,4,27) in expected and limit>=27
        compare(1,0,4,-27);compare(155,27,4,27)
        distinct_compares+=ncase+1
        results[key]={'remaining_degree':degree,'height_limit':str(limit),'integral_finite_slopes':ncase}
    assert max(int(r['height_limit']) for r in results.values())==maxlim
    names=['conic_sections.py','conic-sections.json','conic_height.py','conic-height-results.json','conic-height.log','width3-sections.json','width3-integrality.json']
    out={'decision':'All 23 formerly unresolved charts excluded for positive integral Pell parameters. None produces a positive integral coordinate. This completes only the 76 recorded section charts.','sha256':{n:digest(src/n) for n in names},'cross_multiplied_polynomial_coordinate_identities':n_identity,'verified_integral_bezout_identities':nbz,'signed_primitive_slope_count_independent_cf':len(pairs),'integral_parameters_matching_independent_U_norm_minus_32_orbits':len(expected),'max_denominator_height':str(maxlim),'max_denominator_bits':maxlim.bit_length(),'ordinary_finite_chart_specializations':sum(r['integral_finite_slopes'] for r in results.values()),'direct_monic_group_comparisons_including_explicit_tangent_rechecks':group_count,'distinct_chart_specializations_including_infinity':distinct_compares,'positive_integral_outputs':0,'poles_at_tested_parameters':0,'charts':results}
    rp=Path(__file__).with_name('conic-receipt.json');rp.write_text(json.dumps(out,indent=2)+'\n');print(group_count,distinct_compares,len(expected),len(pairs),digest(rp))
if __name__=='__main__':main()
