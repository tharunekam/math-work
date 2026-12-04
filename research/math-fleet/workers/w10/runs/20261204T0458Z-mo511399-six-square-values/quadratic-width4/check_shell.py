"""Height-four sections of the Sadowski conic, with individually replayable checkpoints."""
import argparse, gzip, hashlib, json, math, os, resource, shutil, sys, time
from functools import cache
from fractions import Fraction
from pathlib import Path
import sympy as S

DIR=Path(__file__).resolve().parent
ROOT=DIR.parent; OLD=ROOT/'sadowski-symbolic'
sys.path[:0]=[str(OLD),str(ROOT/'sadowski-symbolic-independent')]
import conic_sections as cs
import conic_height as ch
import conic_review as independent
sys.set_int_max_str_digits(0)
Z=S.ZZ
v=S.Symbol('v')
t,s=cs.tv,cs.sv
B,C=12*t+7,12*t*t+19*t+8
L=B*C
A2=B+C+L
A1=L*(1+B+C)
R=(-L,-C,-B)
# Monic X=L*x, Y=L*y, with roots -L,-C,-B.
G=((0*L,L), (L*(4*t+1),L*(96*t**3+152*t*t+76*t+12)),
   (L*(21*t+13+3*s)/2,L*(972*t**3+2043*t*t+1458*t+351+(180*t*t+249*t+87)*s)/2))
for X,Y in G:assert Y*Y==(X-R[0])*(X-R[1])*(X-R[2])
def neg(P):return None if P is None else (P[0],-P[1])
def add(P,Q):
    if P is None:return Q
    if Q is None:return P
    x,y=P;u,w=Q
    if x==u:
        if w==-y:return None
        m=(3*x*x+2*A2*x+A1)/(2*y)
    else:m=(w-y)/(u-x)
    z=m*m-A2-x-u
    return z,m*(x-z)-y
@cache
def mult(i,k):
    if k<0:return neg(mult(i,-k))
    if k==0:return None
    if k==1:return G[i]
    if k%2==0:
        p=mult(i,k//2);return add(p,p)
    return add(mult(i,k-1),G[i])
@cache
def base_point(vec):
    return add(add(mult(0,vec[0]),mult(1,vec[1])),mult(2,vec[2]))
def x_section(vec,j):
    p=base_point(vec)
    if p is None:return None if j==0 else R[j-1]/L
    x=p[0]
    if j:
        r=R[j-1]
        if x==r:return None
        x=r+(r-R[j%3])*(r-R[(j+1)%3])/(x-r)
    return x/L
def dense(p):
    return [int(c) for c in p.all_coeffs()]
def as_pair(f):
    nums=f.numer;dens=f.denom
    lc=math.lcm(*(int(z.denominator) for z in list(nums.values())+list(dens.values())))
    items=[{i:int(c*lc) for i,c in pp.items()} for pp in (nums,dens)]
    g=math.gcd(*(abs(z) for part in items for z in part.values()))
    nn,qq=[S.Poly.from_dict({i:z//g for i,z in p.items()},v,domain=Z) for p in items]
    if qq.LC()<0:nn,qq=-nn,-qq
    return nn,qq
def hv(a,m,n,d):
    # Homogeneous Horner, descending coefficients including omitted top powers.
    c=[0]*(d+1-len(a))+a;out=c[0];scale=n
    for x in c[1:]:out=out*m+x*scale;scale*=n
    return out
def exact(f,g,d,m,n):
    den=hv(g,m,n,d)
    return None if den==0 else Fraction(hv(f,m,n,d),den)
def pack(x):
    return gzip.compress((json.dumps(x,sort_keys=True,separators=(',',':'))+'\n').encode(),compresslevel=7,mtime=0)
def chart(vec,j,f):
    name=','.join(map(str,vec))+':'+str(j)
    if f is None:return {'section':name,'classification':'identically_infinity','positive_integer_outputs':[]}
    n,q=as_pair(f);d=int(max(n.degree(),q.degree()))
    # Record canonical integer coefficient arrays, highest degree first.
    r={'section':name,'numerator':dense(n),'denominator':dense(q),'common_degree':d,'positive_integer_outputs':[]}
    if d==0:
        x=Fraction(r['numerator'][0],r['denominator'][0]);r.update(classification='constant',value=str(x))
        return r
    rn,rq=cs.reverse(n,d),cs.reverse(q,d)
    r0,r1=int(S.resultant(n,q)),int(S.resultant(rn,rq));assert r0 and r1
    lcm=math.lcm(r0,r1)
    r.update(resultant_zero_chart=str(r0),resultant_infinity_chart=str(r1),resultant_lcm=str(lcm))
    tmp={'denominator':str(q.as_expr()),'common_degree':d,'necessary_homogeneous_denominator_bound':str(lcm)}
    b=ch.bound(tmp);r['height']=b
    if not b['resolved']:
        r['classification']='unresolved_zero_residual_degree'
        return r
    height=int(b['denominator_height_bound'])
    pairs,seeds=ch.primitive_pell_pairs(height)
    special={}
    for M,N in pairs:
        h=M*M-33*N*N
        tn=4*M*M-54*M*N+178*N*N;sn=-27*M*M+310*M*N-891*N*N
        assert abs(h) in [1,2,4,8,16,32,64,128] and math.gcd(M,N)==1
        if tn%h==0 and sn%h==0 and tn//h>=1:
            T,ss=tn//h,sn//h
            assert ss*ss==33*T*T+46*T+17
            special[M,N]=(T,ss)
    r['primitive_slope_count']=len(pairs);r['finite_integral_slope_count']=len(special)
    special[155,27]=(4,27);special[1,0]=(4,-27)
    poles=[];hits=[]
    for (M,N),(T,ss) in sorted(special.items()):
        x=exact(r['numerator'],r['denominator'],d,M,N)
        if x is None:
            assert hv(r['numerator'],M,N,d)
            poles.append([str(M),str(N),str(T),str(ss)])
        else:
            hit=ch.record_value(T,ss,x)
            if hit:hits.append(hit)
        # Independent group-addition crosscheck at both exceptional base points,
        # and one other t if its slope is covered by this chart.
        if T in (4,47):
            actual=independent.direct_points(T,ss)(vec,j)
            assert actual==x,(name,T,ss,x,actual)
    r.update(classification='complete_global_finite_bound',positive_integer_outputs=hits,poles=poles,distinct_checked_chart_specializations=len(special))
    return r
def names(vec,j):return DIR/('section_'+'_'.join(map(str,vec))+'_'+str(j)+'.json.gz')
def controls():
    previous=json.loads((OLD/'conic-sections.json').read_bytes())
    sel=['-1,0,2:0','0,0,3:3','1,1,1:0','-2,0,1:3']
    for key in sel:
        vtext,j=key.split(':');vec=tuple(map(int,vtext.split(',')))
        n,q=as_pair(x_section(vec,int(j)));row=previous[key]
        assert n==S.Poly(S.sympify(row['numerator']),v,domain=Z)
        assert q==S.Poly(S.sympify(row['denominator']),v,domain=Z)
    return sel
def vectors():
    return sorted((m,n,k) for m in range(-3,4) for n in range(-3,4) for k in range(1,5) if abs(m)+abs(n)+k==4)
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--controls',action='store_true');parser.add_argument('--indices',nargs='*',type=int)
    args=parser.parse_args()
    resource.setrlimit(resource.RLIMIT_CPU,(175,180))
    if args.controls:
        print('Matched historical exact polynomial pairs',controls(),flush=True);return
    vs=vectors();assert len(vs)==25
    for i in (args.indices if args.indices is not None else range(25)):
        vec=vs[i];t0=time.monotonic()
        for j in range(4):
            path=names(vec,j)
            if path.exists():continue
            rec=chart(vec,j,x_section(vec,j));blob=pack(rec)
            if shutil.disk_usage(DIR).free<len(blob)+260000:raise RuntimeError('preserving local disk reserve')
            temp=path.with_suffix('.tmp');temp.write_bytes(blob);temp.replace(path)
            print(i,rec['section'],rec['classification'],rec.get('common_degree'),
                  int(rec.get('height',{}).get('denominator_height_bound',0)).bit_length(),
                  rec.get('finite_integral_slope_count'),rec['positive_integer_outputs'],len(blob),round(time.monotonic()-t0,3),flush=True)
if __name__=='__main__':main()
