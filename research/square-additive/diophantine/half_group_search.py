"""Test every admitted signed half-divisor coset near the original four marked rows."""
import argparse,itertools,json,math,subprocess,time
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from asymmetric_report import certificate
from half_classes import half,registry
from genus_two_intersections import sqrtq
from pade_exact import divide,ev,monic,mul,plus,scale,trim
from transpose_search import rational_square

ONE=([F(1)],[])
def qr(a,b):
    z=b[-1];quot,rem=divide(a,scale(b,F(1)/z));return scale(quot,F(1)/z),rem
def bezout(a,b):
    s,t,ss,tt=[F(1)],[],[],[F(1)]
    while b:
        q,r=qr(a,b);a,b=b,r;s,ss=ss,plus(s,mul(q,ss),-1);t,tt=tt,plus(t,mul(q,tt),-1)
    z=F(1)/a[-1];return scale(a,z),scale(s,z),scale(t,z)
def exact(a,b):
    q,r=qr(a,b);assert not r;return q
def neg(d):return d[0],scale(d[1],-1)
def group_add(f,a,b):
    if a==ONE:return b
    if b==ONE:return a
    u,v=a;w,z=b
    if u==w and v==neg(b)[1]:return ONE
    d1,l,r=bezout(u,w);d,k,h=bezout(d1,plus(v,z));U=exact(mul(u,w),mul(d,d))
    N=plus(mul(k,plus(mul(mul(l,u),z),mul(mul(r,w),v))),mul(h,plus(mul(v,z),f)))
    _,V=qr(exact(N,d),U)
    while len(U)>3:
        W=exact(plus(f,mul(V,V),-1),U);U=scale(W,F(1)/W[-1]);V=neg((U,qr(V,U)[1]))[1]
    assert qr(plus(f,mul(V,V),-1),U)[1]==[];return U,V

def point(t,y):return [-F(t),F(1)],[F(y)] if y else []
def candidate_points(f,d):
    U,V=d
    if len(U)==1:ts=[]
    elif len(U)==2:ts=[-U[0]]
    else:
        disc=U[1]**2-4*U[0];ts=sorted({(-U[1]+sg*sqrtq(disc))/2 for sg in (1,-1)}) if rational_square(disc) else []
    assert all(ev(f,t)==ev(V,t)**2 and ev(U,t)==0 for t in ts);return ts
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for k in ['base','extra','binary','out']:ap.add_argument('--'+k,type=Path,required=True)
    ap.add_argument('--radius',type=int,default=1);ap.add_argument('--primes',type=int,default=6);ap.add_argument('--first',type=int);ap.add_argument('--start',type=int,default=0);o=ap.parse_args();start=time.monotonic()
    B=json.loads(o.base.read_bytes());E=json.loads(o.extra.read_bytes());G=registry([o.base.parent/n for n,h in B['sources']]);TT=B['torsion_subsets'];counts=Counter();per=[];ih=sha256();oh=sha256();ph=sha256();fives=[]
    cases=E['cases'][o.start:None if o.first is None else o.start+o.first]
    for pos,(i,qs,admitted) in enumerate(cases):
        g=G[i];c=[F(x*x) for x in g['roots']];ts=sorted(g['known']);qs=list(map(F,qs));f=monic([-x for x in c]);m=4+len(qs);guards=[]
        gens=[];P=[]
        for t in ts:
            u,e,_=half(t,c);v=divide(e,u)[1];d=(u,v);gens.append(d);p=point(t,sqrtq(ev(f,t)));P.append(p)
            assert group_add(f,d,d)==neg(p)
        gens.extend(point(t,sqrtq(ev(f,t))) for t in qs);gd=gens+P+[point(-v,0) for v in c]
        admissible=[(a+(b<<4),sum(1<<h for h in TT[j])) for a,b,j in admitted if b]
        if not admissible:continue
        wire=[i,len(gd),len(admissible),*c]
        for u,v in gd:wire.extend([len(u),len(v),*u,*v])
        for a,b in admissible:wire.extend([a,b])
        data=(' '.join(map(str,wire))+'\n').encode();ih.update(data)
        raw=subprocess.check_output([o.binary.resolve(),str(o.primes),str(o.radius)],input=data);oh.update(raw)
        L=[z.split() for z in raw.decode().splitlines()];assert int(L[0][1])==i;tested,surv=map(int,L[0][2:]);assert surv==len(L)-1
        sums={};shifts={};chartrows=set();polycounts=Counter()
        for _,_,hs,ms,ss in L[1:]:
            h,sign,sh=map(int,(hs,ms,ss));par,tor=admissible[h]
            key=(h,sign)
            if key not in sums:
                S=ONE
                for j,q in enumerate(gens):
                    if par>>j&1:S=group_add(f,S,neg(q) if sign>>j&1 else q)
                for j in range(5):
                    if tor>>j&1:S=group_add(f,S,point(-c[j],0))
                sums[key]=S
            if sh not in shifts:
                S=ONE;k=sh
                for q in P:
                    k,r=divmod(k,2*o.radius+1);v=r-o.radius
                    for z in range(abs(v)):S=group_add(f,S,neg(q) if v<0 else q)
                assert not k;shifts[sh]=S
            d=group_add(f,sums[key],shifts[sh]);rr=candidate_points(f,d);score=[t for t in rr if all(rational_square(t+b) for b in c)]
            ph.update((json.dumps([i,h,sign,sh,[list(map(str,poly)) for poly in d],list(map(str,score))],separators=(',',':'))+'\n').encode())
            polycounts[(len(d[0])-1,len(rr),len(score))]+=1;chartrows.update(score)
            for t in score:
                if t not in ts:
                    cert=certificate([*ts,t],c);v=[i,str(t),h,sign,sh,cert]
                    if v not in fives:fives.append(v);print('FIVE',v,flush=True);Path(str(o.out)+'.fifth.json').write_text(json.dumps(fives)+'\n')
        counts.update(charts=1,tested=tested,finite_survivors=surv,full_row_occurrences_across_charts=len(chartrows));per.append([i,tested,surv,list(map(str,sorted(chartrows))),[[*a,b] for a,b in sorted(polycounts.items())]])
        if pos%50==0:print(pos,i,dict(counts),flush=True)
    st=dict(base_sha256=sha256(o.base.read_bytes()).hexdigest(),extra_sha256=sha256(o.extra.read_bytes()).hexdigest(),start=o.start,stop=o.first,radius=o.radius,primes=o.primes,counts=counts,input_sha256=ih.hexdigest(),native_sha256=oh.hexdigest(),exact_sha256=ph.hexdigest(),per_chart=per,witnesses=fives,seconds=time.monotonic()-start)
    o.out.write_text(json.dumps(st,separators=(',',':'))+'\n');print(dict(counts),'witnesses',len(fives),flush=True)
if __name__=='__main__':main()
