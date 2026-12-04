from reznick_grid import *
from pathlib import Path
l=s.Symbol('l')
out=set()
for path in Path('.').glob('sections_*.txt'):
 if 'stats' in path.name:continue
 for L in path.read_text().splitlines():
  left,right=L.split('/')
  _,k,mask,*a=left.split()
  k=int(k); mask=int(mask); a=list(map(int,a));b=list(map(int,right.split()))
  x=l**k; f=s.cancel(sum(v*x**i for i,v in enumerate(a))/sum(v*x**i for i,v in enumerate(b)))
  out.add((f,mask))
for f,mask in sorted(out,key=str):
 for i in [1,2]:
  for j in [7,8]:
   if mask & (1<<((i-1)*2+j-7)):
    Fv=[None]+[s.factor(F[k].subs({u:l**3,t:f})*(l if k%2==0 else 1)) for k in range(1,9)]
    arr=[-Fv[4],-Fv[5],-Fv[i],Fv[3],Fv[6],Fv[3-i],-Fv[j],Fv[15-j]]
    expr=s.factor(Fv[4]**3-Fv[i]**3-Fv[j]**3)
    num,den=s.fraction(expr)
    c1,fac1=s.factor_list(num);c2,fac2=s.factor_list(den)
    rt=s.real_root(c1/c2,3)*s.prod(h**(v//3) for h,v in fac1)/s.prod(h**(v//3) for h,v in fac2)
    ok=s.factor(rt**3-expr)==0
    if ok:arr.append(s.factor(rt))
    eq=[(a,b,sg) for a in range(len(arr)) for b in range(a) for sg in [1,-1] if s.factor(arr[a]-sg*arr[b])==0]
    print(f, i,j,ok,eq,flush=True)
