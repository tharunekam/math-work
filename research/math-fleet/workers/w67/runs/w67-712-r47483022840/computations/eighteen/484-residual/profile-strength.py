"""Test marked E484/A113 profiles after cloning bounds at 19 and one-weight real perturbations."""
from fractions import Fraction
from pathlib import Path
import importlib.util,json,subprocess
from profile import domain,hist
P=Path(__file__).resolve().parent
upper=Fraction(14993367693127837,26880000000000000)
B=1081
def limits(u):
    # 3(B+Lt+(6+u)t²)/(18+t)³ is the density after changing one mass 1 to 1+t.
    # Quotients give rigorous necessary integer cutoffs using exact rational sample points.
    lower={};higher={}
    for q in range(1,20):
        for n in range(-q,4*q+1):
            if not n:continue
            t=Fraction(n,q); v=(upper*(18+t)**3/3-B-(6+u)*t*t)/t
            if t<0:lower[t]=-((-v.numerator)//v.denominator)
            else:higher[t]=v.numerator//v.denominator
    x=max(lower,key=lower.get);y=min(higher,key=higher.get)
    return lower[x],higher[y],str(x),str(y)
cuts={u:limits(u) for u in range(-5,6)}
rows=[];labels={};excluded=[0,0];used=set()
for H in range(25,33):
    for j,U in enumerate(hist(18,-5,5,69-2*H)):
        opts={}
        for u in set(U):
            a=set(tuple(t[:3]) for t in domain(H,U,u))
            b={w for w in a if w[2]+u<=4}
            c={w for w in b if cuts[u][0]<=183+2*w[2]+u-w[0]<=cuts[u][1]}
            excluded[0]+=len(a)-len(b);excluded[1]+=len(b)-len(c)
            opts[u]=sorted(c);used.add(u)
        labels[H,j]=list(U);rows.append(f'{H} {j}')
        for u in U:
            v=opts[u];rows.append(str(len(v))+' '+' '.join(' '.join(map(str,x)) for x in v))
proc=subprocess.run([P/'fast-profile'],input='\n'.join(rows),text=True,capture_output=True,check=True)
tot={};survive={}
for row in proc.stdout.splitlines():
    H,j,ok=map(int,row.split());tot[H]=1+tot.get(H,0)
    if ok:survive.setdefault(H,[]).append(labels[H,j])
print(json.dumps({'objective':'necessary conditions only','tested':tot,'surviving':{k:len(survive.get(k,[])) for k in tot},'degree_bound_witnesses':{u:cuts[u] for u in sorted(used)},'discarded_local_option_occurrences':excluded,'profiles':survive},indent=1))
