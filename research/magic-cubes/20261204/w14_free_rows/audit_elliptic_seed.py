"""Independent determinant and point-count checks, using the recorded good primes."""
import ast
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import os
from collections import Counter
ROOT=Path(__file__).resolve().parents[1]
PKG=ROOT/'w14_constructive'
keys=[([-8,1,2],2,3),([9,1,-3],2,3),([1,4,16],1,2),([-8,1,2],1,2)]
# Obtain branch functions with native elliptic multiplication, using the
# Weierstrass difference convention instead of the signed-sum implementation.
gp = r"""
model(ids,i,j,e)={
  my(d=x^3-1,E=ellinit([0,0,0,0,-432*d^2]),P=[12*d/(x-1),36*d*(x+1)/(x-1)]);
  my(U=vector(3,k,my(Q=ellmul(E,P,ids[k]));(Q[2]-36*d)/(6*Q[1])));
  my(F=(U[j]^3-U[i]^3)*d^e,N=numerator(F),B=denominator(F),c=pollead(N)/pollead(B),A=[1,1]);
  foreach([[N,1],[B,-1]],v,my(M=factor(v[1]));for(k=1,matsize(M)[1],
      my(q=(v[2]*M[k,2])%3);if(q,A[q]*=M[k,1]/pollead(M[k,1]))));
  [c,A[1],A[2]];
};
cert(dat,d,e,p)={
  my(c=Mod(dat[1]/d^e,p),a=dat[2]*Mod(1,p),b=dat[3]*Mod(1,p),deg=poldegree(a)+2*poldegree(b));
  if(deg%3||poldegree(gcd(a*b,deriv(a*b)))>0,error("bad prime"));
  my(ap=p+1-ellcard(ellinit([0,0,0,0,-432],p)),tr=0,det=1);
  for(k=1,2,
    my(h=k*deg/3-1-if(k==2,poldegree(b),0),f=(c*a)^((p-1)*k/3)*b^(((2*k)%3)*(p-1)/3));
    my(M=matrix(h,h,i,j,polcoef(f,p*j-i)));tr+=trace(M);det*=matdet(ap*matid(h)-M);
  );
  if(!det,error("determinant zero"));
  my(C=0);
  for(i=0,p,
    my(v=if(i==p,c,c*subst(a,x,i)*subst(b,x,i)^2));
    C+=if(!v,1,if(v^((p-1)/3)==1,3,0));
  );
  if((lift(tr)-(p+1-C))%p,error("trace vs direct point count"));
};
"""
lines=(PKG/'elliptic_seed_rank.log').read_text().splitlines()
family=-1
count=Counter()
for line in lines:
    if line.startswith('family '):
        family+=1;e=0
    if 'certificates ' in line:
        e+=1
        ids,i,j=keys[family]
        gp+=f"dat=model({ids},{i},{j},{e});\n"
        for d,p in ast.literal_eval(line.split('certificates ')[1]):
            if p:
                gp+=f"cert(dat,{d},{e},{p});\n"
                count[tuple(ids),i,j,e]+=1
gp+='print("independent checks passed");\nquit;\n'
with TemporaryDirectory() as tmp:
    script=Path(tmp)/'check.gp'
    script.write_text(gp)
    runtime=ROOT/'elliptic/runtime/usr'
    env=dict(os.environ,LD_LIBRARY_PATH=str(runtime/'lib/x86_64-linux-gnu'))
    r=run([str(runtime/'bin/gp'),'-fq','-s','256M',str(script)],capture_output=True,text=True,env=env)
    if r.returncode or r.stderr or 'independent checks passed' not in r.stdout:
        raise RuntimeError((r.stderr,r.stdout))
for key,n in count.items():print(*key,n)
print('determinant and independent point-count checks',sum(count.values()))
