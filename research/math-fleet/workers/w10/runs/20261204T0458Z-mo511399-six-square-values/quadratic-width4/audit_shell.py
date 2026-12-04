"""Independent height, Pell enumeration, integer Bezout and specialized group checks."""
import argparse, gzip, hashlib, json, math, resource, sys, time
from fractions import Fraction
from pathlib import Path
import sympy as sp

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'sadowski-symbolic-independent'))
import conic_review as cr
sys.set_int_max_str_digits(0)
v=sp.Symbol('v')
def dig(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def read(path):return json.loads(gzip.decompress(path.read_bytes()))
def nc(coeffs):
    return sp.Poly.from_list(coeffs,gens=v,domain=sp.ZZ)
def ev(coeffs,d,m,n):
    return sum(c*m**(len(coeffs)-1-i)*n**(d+1-len(coeffs)+i) for i,c in enumerate(coeffs))
def root(x,k):
    lo,hi=0,1
    while hi**k<x:hi*=2
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**k>=x:hi=mid
        else:lo=mid
    return hi
def height(row):
    q=nc(row['denominator']);d=row['common_degree'];norm=nc([1,0,-33]);e=0
    while True:
        z,r=sp.div(q,norm)
        if not r.is_zero:break
        q=z;e+=1
    h=d-2*e
    assert h>0
    coeff=list(reversed([int(x) for x in q.all_coeffs()]))
    B=sum(c*33**(i//2) for i,c in enumerate(coeff) if i%2==0)
    A=sum(c*33**(i//2) for i,c in enumerate(coeff) if i%2)
    J=abs(B)+6*abs(A)
    assert B*B!=33*A*A
    K=sum(j*abs(c)*6**(j-1) for j,c in enumerate(coeff) if j)
    L=math.lcm(abs(int(row['resultant_zero_chart'])),abs(int(row['resultant_infinity_chart'])))
    N=max(7,root(52*K*J,2),root(2*J*L,h));b=row['height']
    assert (e,h,A,B,J,K,L,N)==(b['removed_norm_power'],b['remaining_homogeneous_degree'],int(b['remainder_A']),int(b['remainder_B']),int(b['J']),int(b['derivative_K']),int(row['resultant_lcm']),int(b['denominator_height_bound']))
    return N
def main():
    parser=argparse.ArgumentParser();parser.add_argument('lo',type=int);parser.add_argument('hi',type=int);parser.add_argument('--bezout',action='store_true');args=parser.parse_args()
    resource.setrlimit(resource.RLIMIT_CPU,(170,176))
    vs=sorted((m,n,k)for m in range(-3,4)for n in range(-3,4)for k in range(1,5)if abs(m)+abs(n)+k==4)
    records={r['section']:r for r in (read(f)for f in HERE.glob('section_*.json.gz'))}
    assert len(records)==100 and all(r['classification']=='complete_global_finite_bound' for r in records.values())
    targets=[(','.join(map(str,vec))+':'+str(j),vec,j) for vec in vs[args.lo:args.hi] for j in range(4)]
    Nmax=max(height(row) for row in records.values())
    true_t=cr.via_parameters(Nmax);true_slopes=cr.norm_slope_pairs(Nmax);assert all((m,n) in true_slopes for m,n,t,s in true_t)
    out={}
    for key,vec,j in targets:
        row=records[key];Nmax1=height(row)
        n,q=nc(row['numerator']),nc(row['denominator']);d=max(n.degree(),q.degree());assert d==row['common_degree']
        if args.bezout:
            for a,b,r in ((n,q,int(row['resultant_zero_chart'])),(cr.reciproc(n,d),cr.reciproc(q,d),int(row['resultant_infinity_chart']))):
                cr.bz(a,b,r)
            out[key]={'integral_bezout_identities':2};continue
        actualpairs={(m,n,t,s)for m,n,t,s in true_t if n<=Nmax1}
        assert len(actualpairs)==row['finite_integral_slope_count']
        assert len([(m,n)for m,n in true_slopes if n<=Nmax1])==row['primitive_slope_count']
        actualpairs.update([(1,0,4,-27),(155,27,4,27)])
        assert len(actualpairs)==row['distinct_checked_chart_specializations']
        hits=[];poles=[]
        for m,n0,T,ss in actualpairs:
            F,Q=ev(row['numerator'],d,m,n0),ev(row['denominator'],d,m,n0)
            X=Fraction(F,Q) if Q else None
            actual=cr.direct_points(T,ss)(vec,j)
            assert actual==X,(key,m,n0,T,ss)
            if X is None:poles.append([str(m),str(n0),str(T),str(ss)])
            elif X>0 and X.denominator==1:hits.append([str(T),str(ss),str(X)])
        assert sorted(poles)==sorted(row['poles']) and row['positive_integer_outputs']==hits==[]
        out[key]={'independent_checked_specializations':len(actualpairs),'finite_primitive_slopes':row['primitive_slope_count'],'finite_integral_slopes':len(actualpairs)-1,'poles':len(poles)}
    mode='bezout' if args.bezout else 'group'
    dest=HERE/f'audit-{mode}-{args.lo}-{args.hi}.json'
    dest.write_text(json.dumps({'mode':mode,'primitive_slopes_at_global_bound':len(true_slopes),'original_integral_parameters_at_global_bound':len(true_t),'records':out},sort_keys=True,separators=(',',':'))+'\n')
    print(mode,len(targets),dest.name,dig(dest),flush=True)
if __name__=='__main__':main()
