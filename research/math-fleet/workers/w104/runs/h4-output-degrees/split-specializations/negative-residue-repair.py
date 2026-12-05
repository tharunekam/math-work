"""Find a simple rational fibre in a degree compatible with the certified constant bound."""
from math import gcd,lcm
from pathlib import Path
import json,runpy
ROOT=Path(__file__).resolve().parent
F=runpy.run_path(str(ROOT/'rational-simple-witness.py'))
V=runpy.run_path(str(ROOT/'verify-negative-cores.py'))
C=runpy.run_path(str(ROOT/'fast-factor-count-verifier.py'))
def minpoly(y,f):
    conj=[];t=y
    while t not in conj:
        conj.append(t);t=F['times'](t,t,f)
    a=[1]
    for v in conj:
        z=[0]*(len(a)+1)
        for i,c in enumerate(a):
            z[i]^=F['times'](v,c,f);z[i+1]^=c
        a=z
    assert set(a)<={0,1}
    return sum(c<<i for i,c in enumerate(a))
def repair(row):
    s=row['s'];G=row['bound']
    for m in [13,11,9,8,7,6,5,4,3,17,19]:
        if 2%gcd(G,m):continue
        f,E,pairs=F['field'](m);N=(1<<m)-1
        hist={}
        for x,u,v,ratio in pairs:
            if ratio*(s+1)%N==0:continue
            y=E[-s*u%N]^E[-s*v%N];hist[y]=hist.get(y,0)+1
        seen=set()
        for y,hits in sorted(hist.items(),key=lambda item:-item[1]):
            if hits<3:break
            h=minpoly(y,f)
            if h in seen:continue
            seen.add(h)
            e=h.bit_length()-1
            if h==2:continue
            e,P=V['specialization'](s,h)
            if V['V']['pgcd'](P,V['V']['derivative'](P))!=1:continue
            ds=[i for i in range(e,m+1,e) if m%i==0]
            Fct={i:v for i,v in C['degree_counts'](P,ds).items() if v}
            k=sum(i*v for i,v in Fct.items())//e;assert k==2*hits
            row['even_lower']=k;row['partial']=dict(h=hex(h),degree=e,selected=Fct,
                extension=lcm(*Fct),lower=k)
            return row
    raise ValueError(s)
if __name__=='__main__':
    p=ROOT/'negative-cores-257-1023.json';rows=json.loads(p.read_text());fixed=[]
    for i,r in enumerate(rows):
        if r['even_lower']<6:
            rows[i]=repair(r);fixed.append(rows[i]);print(r['s'],r['even_lower'],flush=True)
    (ROOT/'negative-extra-specializations.json').write_text(json.dumps(fixed,separators=(',',':'))+'\n')
    (ROOT/'negative-final-257-1023.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')
