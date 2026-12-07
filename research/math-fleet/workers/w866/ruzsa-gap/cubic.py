from math import isqrt
import json
from pathlib import Path
out=[]
for p in range(7,140):
    if any(p%d==0 for d in range(2,isqrt(p)+1)):
        continue
    m=p-1
    for g in range(2,p):
        a=1;power=[]
        for _ in range(m):
            power.append(a);a=a*g%p
            if a==1:break
        if len(power)!=m:continue
        ts=0
        for d in range(1,m):
            w=(2*(d+1)*(d+2)*(d+3)*pow(3,-1,p)+2-4*d)%p
            ts+=w*pow(1-power[d],-1,p)
        pred=(-15-ts)%p
        if p<=31:
            live=0
            for c in range(1,p):
                for u in range(p):
                    v=1
                    for j in range(2*m):
                        v=v*(u+j-c*power[j%m])%p
                        if v==0:break
                    live=(live+v*u**3)%p
            assert pred==live,(p,g,pred,live)
        out.append({'p':p,'g':g,'S3':pred,'direct':p<=31})
for z in out:
    p,g=z['p'],z['g'];other=next(w['S3'] for w in out if w['p']==p and w['g']==pow(g,-1,p));assert (z['S3']+other+18)%p==0
Path(__file__).with_name('cubic-result.json').write_text(json.dumps(out,separators=(',',':'))+'\n');print(len(out),'primitive pairs;',sum(z['direct'] for z in out),'direct equality cross-checks')
