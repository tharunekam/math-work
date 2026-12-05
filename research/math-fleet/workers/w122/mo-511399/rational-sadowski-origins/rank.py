from fractions import Fraction as Q
from pathlib import Path
from math import prod
import json,subprocess,sys
from rational import generate,root
from layout import gp
p=Path(__file__).resolve().parent
H=int(sys.argv[1]);height=int(sys.argv[2]);old,rows,meta=generate(H);out=[]
small=[]
for row in rows:
    words=row.split(); roots=tuple(map(int,words[:3]))
    m,t,s,K=meta[roots]
    if max(abs(Q(t).numerator),Q(t).denominator)>height:continue
    pts=[words[7+2*i:9+2*i] for i in range(3)]
    qs='['+','.join('['+','.join(pt)+']' for pt in pts)+']'
    a,b,c=roots;aa=-(a+b+c);bb=a*b+a*c+b*c;cc=-a*b*c
    code=f'E=ellinit([0,{aa},0,{bb},{cc}]);r=ellrank(E,2,{qs});print(r[1]," ",r[2]," ",r[3]);for(i=1,#r[4],print(r[4][i][1]," ",r[4][i][2]));\n'
    try:run=subprocess.run([gp(),'-fq','-s','40000000'],input=code,text=True,capture_output=True,timeout=18)
    except subprocess.TimeoutExpired:continue
    lines=run.stdout.splitlines()
    if not lines:continue
    low,up,sh=map(int,lines[0].split());points=[x.split() for x in lines[1:]]
    for x,y in points:
        U,V=map(Q,(x,y));assert V*V==prod(U-z for z in roots)
    rec=dict(m=m,t=t,roots=roots,lower=low,upper=up,points=points)
    out.append(rec)
    if len(points)>3:
        w=[*map(str,roots),str(len(points)),'0','0','3',*(v for P in points for v in P),*(str(v) for r in roots for v in (r,0,0))]
        small.append(' '.join(w));print(t,low,up,len(points),flush=True)
(p/f'small-ranks-{H}-{height}.json').write_text(json.dumps(out))
(p/f'small-ranks-{H}-{height}.input').write_text('\n'.join(small)+'\n')
print('checked',len(out),'extra',len(small),flush=True)
