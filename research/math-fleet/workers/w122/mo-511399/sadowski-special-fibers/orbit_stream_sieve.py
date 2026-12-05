"""Certify entire norm streams using only a finite ring, without expanding the unit."""
from pathlib import Path
from itertools import product
from math import isqrt,prod,lcm
from collections import Counter
from hashlib import sha256
from sympy import factorint,sqrt_mod,primerange
from pell_fibers import combine
from orbit_sieve import periodic,eliminate
from replay_exponents import matrix_product
import json,subprocess,sys
root=Path(__file__).resolve().parent
I=(1,0,0,1)
def prefixes(D,k):
    h=isqrt(D);terms=[]
    for p,e in factorint(k).items():
        opts=[(1,[0])]
        for j in range(1,e+1):
            q=p**(2*j);r=list(map(int,sqrt_mod(D,q,all_roots=True)))
            if r:opts.append((q,r))
        terms.append(opts)
    starts=[];finite=set()
    for group in product(*terms):
        M=1;rs=[0]
        for m,ss in group:
            rs=[combine(z,M,b,m) for z in rs for b in ss];M*=m
        g=k//isqrt(M)
        for z in rs:
            p,q=-z,M;n=0;A,B,C,H=I
            while not(q>0 and p<=h and p+q>h and p+h>=q):
                t=(p+h+(q<0))//q;n+=1
                A,B,C,H=A*t+B,A,C*t+H,C;p=t*q-p;assert (D-p*p)%q==0;q=(D-p*p)//q
                if q==(-1)**n:
                    u=M*A+z*C
                    if u>0 and C>0:assert u*u-D*C*C==M;finite.add((g*u,g*C))
            starts.append([M,z,p,q,n,C,H])
    return starts,sorted(finite)
def cycle(D,mod,cap,states):
    h=isqrt(D);assert D<2**64 and h*h!=D
    inputs=[f'{D} {h} {mod} {cap} {len(states)}']+[f'{p} {q}' for p,q in sorted(states)]
    r=subprocess.run([str(root/'cycle_residues')],input='\n'.join(inputs)+'\n',text=True,capture_output=True)
    if r.returncode:raise ValueError((D,r.returncode,r.stderr[-250:]))
    entries={};total=None
    for row in r.stdout.splitlines():
        key,ps,qs,ns,*rs=row.split();p,q,n=map(int,(ps,qs,ns));v=tuple(map(int,rs));assert len(v)==4
        assert (v[0]*v[3]-v[1]*v[2]-(-1)**n)%mod==0
        if key=='F':total=n,v
        else:assert key=='S' and (p,q) in states;entries[p,q]=n,v
    assert total is not None
    return entries,total
def get_streams(D,k,mod,cap):
    h=isqrt(D);pref,direct=prefixes(D,k)
    ix,(pd,full)=cycle(D,mod,cap,{(p,q) for M,z,p,q,n,c,h0 in pref})
    X,Y=(h*full[2]+full[3])%mod,full[2]
    sign=(-1)**pd
    assert (X*X-D*Y*Y-sign)%mod==0
    E,F=(X,Y) if sign==1 else ((X*X+D*Y*Y)%mod,2*X*Y%mod)
    assert (E*E-D*F*F-1)%mod==0
    starts=[]
    for M,z,p,q,n,c,d in pref:
        if (p,q) not in ix:continue
        i,pr=ix[p,q];g=k//isqrt(M)
        if not i:tail=I;steps=0
        else:
            v=1 if i%2==0 else -1;a,b,cc,dd=pr
            inv=tuple(x*v%mod for x in (dd,-b,-cc,a))
            tail=matrix_product(inv,full,mod);steps=pd-i
        C=(c*tail[0]+d*tail[2])%mod;H=(c*tail[1]+d*tail[3])%mod
        u,v=g*(h*C+H)%mod,g*C%mod;norm=(-1)**(n+steps)
        assert (u*u-D*v*v-norm*k*k)%mod==0
        if norm<0:
            if sign>0:continue
            u,v=(u*X+D*v*Y)%mod,(u*Y+v*X)%mod
        assert (u*u-D*v*v-k*k)%mod==0
        starts.append([M,z,u,v])
    return E,F,pd,starts,direct,len(pref)
def test(t,j,D,i,l,cap,pmax):
    z=next(s for s in json.loads((root/'integral-classes.json').read_bytes()) if s['t']==t)
    A=[1,12*t+7,12*t*t+19*t+8];d=z['classes'][j]['squarefree'];a,b=A[i],A[l];h,g,k=2*a*b,a+b,b-a
    check=a*b*d[3-i-l];assert check%D==0 and isqrt(check//D)**2==check//D
    ps=list(map(int,primerange(2,pmax+1)));mods=[]
    for p in ps:
        v=1
        while h%(p*v)==0:v*=p
        mods.append(p*v)
    mod=lcm(*mods);E,F,pd,streams,finite,allstreams=get_streams(D,k,mod,cap)
    table=[];survivors=[]
    for M,z,u,v in streams:
        calls=[]
        for p in ps:
            r=periodic(A,d,h,g,D,E,F,u,v,p)
            if r is not None:
                calls.append((p,*r))
                if not r[1]:break
        result=eliminate(calls)
        if result:
            used,L=result;cs=[[p,q,rs] for p,q,rs in calls if p in used];table.append([M,z,u,v,L,cs])
        else:survivors.append([M,z,u,v])
    marks=[]
    for u,v in finite:
        x,rem=divmod(u-g,h)
        if rem or x<=0:continue
        forms=[1+f*x for f in A]
        if all(w%f==0 and isqrt(w//f)**2==w//f for w,f in zip(forms,d)):
            y=isqrt(prod(forms));assert y*y==prod(forms);marks.append([x,y])
    out=dict(t=t,class_id=j,abc=A,squarefree=d,D=D,pair=[i,l],primes=ps,modulus=mod,period=pd,E=E,F=F,streams=allstreams,aligned=len(streams),finite=finite,finite_marks=marks,obstructions=table,surviving=survivors)
    (root/f'stream-class-{t}-{j}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print('STREAM',t,j,D,pd,allstreams,len(streams),len(finite),len(marks),len(survivors),flush=True)
    return out
if __name__=='__main__':test(*map(int,sys.argv[1:]))
