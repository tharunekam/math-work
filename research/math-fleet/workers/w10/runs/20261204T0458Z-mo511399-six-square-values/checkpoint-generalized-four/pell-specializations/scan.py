"""Use certified local Kummer conditions to shrink the divisor-class Pell search."""
from math import gcd,isqrt,prod
from pathlib import Path
import sys,json,time
from sympy import factorint,isprime
here=Path(__file__).resolve().parent
sys.path[:0]=[str(here.parent/'last-five-curve'),str(here.parent/'elliptic-search')]
from local_descent import conduct
from cf_residue import residue_bounded
from cf_pell import bounded
from cf_partial import mods,local
def known(t,s):
 return sorted([t,4*t+1,(21*t+13+3*s)//2,(21*t+13-3*s)//2,(16*t*t+20*t+5)*(144*t**3+276*t*t+157*t+24)])
def miniselmer(row,extra):
 t=row['t'];s=row['s'];b=12*t+7;c=12*t*t+19*t+8;xs=known(t,s)
 ps=set(extra)|{2}
 for d in row['factors'].values():ps.update(map(int,d.keys()))
 for p in ps:assert p<(1<<64) and isprime(p),(p,'no deterministic primality check')
 sel=conduct(1,b,c,[0]+xs,sorted(ps));pr=sel['candidate_primes'];n=len(pr)
 def bits(value):
    mask=0
    for j,p in enumerate(pr[1:],1):
        while value%p==0:mask^=1<<j;value//=p
    assert value==1;return mask
 def dec(mask):return prod(p for j,p in enumerate(pr) if mask>>j&1)
 bb,cc=bits(b),bits(c)
 vset=[0]
 for v in sel['global_basis']:vset += [u^v for u in vset]
 ks=set();count=0
 for v in vset:
    d1=v%(1<<n);d2=v>>n
    ds=[dec(d1^d2^bb^cc),dec(d2^cc),dec(d1^bb)]
    if min(ds)<0:continue
    if any(y%d or gcd(a,d)!=1 for y,a,d in zip([(1-b)*(1-c),(b-1)*(b-c),(c-1)*(c-b)],[1,b,c],ds)):continue
    count+=1;ks.add(ds[2])
 sel['integer_compatible_class_count']=count;sel['singled_squareclasses']=sorted(ks)
 return sel
def run(row,extra,exp):
 t,s=row['t'],row['s'];b=12*t+7;c=12*t*t+19*t+8;xs=known(t,s);T=10**exp;assert max(xs)<=T
 t0=time.monotonic();sel=miniselmer(row,extra);ks=sel['singled_squareclasses']
 (here/f'selmer-{t}.json').write_text(json.dumps(sel,separators=(',',':'))+'\n')
 found=set();details=[];N=(b-1)**2;umax=2*b*T+1+b
 for k in ks:
    if not all(local(1%m,b%m,c%m,k%m,m) for m in mods):continue
    D=b*k;h=isqrt(D);fun=bounded if h*h==D or N//(2*h)<150 else residue_bounded
    pts=fun(D,N,umax);xset=set()
    for U,V in pts:
        if U<=1+b or (U-1-b)%(2*b) or V%2:continue
        x=(U-1-b)//(2*b);v=c*x+1
        if v%k or isqrt(v//k)**2!=v//k:continue
        F=(1+x)*(1+b*x)*v;assert isqrt(F)**2==F;xset.add(x)
    found.update(xset);details.append([k,fun.__name__,len(pts),sorted(xset)])
 assert set(xs)<=found;out=dict(index=row['index'],t=t,s=s,abc=[1,b,c],upper_bound=str(T),raw_classes=row['num_squareclasses'],selmer_dim=sel['global_selmer_dimension'],known_dim=sel['known_dimension'],singled_classes_after_selmer=len(ks),searched_classes=len(details),pell_solutions=sum(v[2] for v in details),classes=details,all_x=sorted(found),square_roots=[str(isqrt((1+x)*(1+b*x)*(1+c*x))) for x in sorted(found)],seconds=round(time.monotonic()-t0,4))
 (here/f'complete-{t}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
 print('t',t,'raw',out['raw_classes'],'selmer',out['selmer_dim'],'classes',len(ks),'scanned',len(details),'Pell',out['pell_solutions'],'new',sorted(found-set(xs)),'seconds',out['seconds'],flush=True)
if __name__=='__main__':
 rows=json.loads((here/'preflight.json').read_text())
 for ix in map(int,sys.argv[1:]):
    row=next(r for r in rows if r['index']==ix);t=row['t'];c=12*t*t+19*t+8
    assert not row['unresolved_cofactors']
    cfac={int(p):int(e) for p,e in factorint(c,limit=5000).items()}
    if not all(isprime(p) and p<2**64 for p in cfac):
        print('unresolved c factor',ix,cfac,flush=True);continue
    row['c_factors']=cfac;run(row,set(cfac),120)
