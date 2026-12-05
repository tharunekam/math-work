from fractions import Fraction as Q
from math import prod
from pathlib import Path
import json,subprocess,sys
from rational import root,p as helpers,edge
from collections import Counter
from layout import gp
p=Path(__file__).resolve().parent
def reduce_one(row):
    E=row['roots'];a,b,c=E;aa=-(a+b+c);bb=a*b+a*c+b*c;cc=-a*b*c
    ps='['+','.join('['+','.join(z)+']' for z in row['points'])+']'
    prog=f'default(parisizemax,180000000);\nE=ellinit([0,{aa},0,{bb},{cc}]);V={ps};W=ellsaturation(E,V,1000);T=qflllgram(ellheightmatrix(E,W));\nfor(j=1,#W,P=[0];for(i=1,#W,P=elladd(E,P,ellmul(E,W[i],T[i,j])));print(P[1]," ",P[2]));print("det ",matdet(T));\n'
    r=subprocess.run([gp(),'-fq','-s','40000000'],input=prog,text=True,capture_output=True,timeout=90,check=True)
    lines=r.stdout.strip().splitlines()
    assert lines[-1] in ('det -1','det 1'),(r.stdout,r.stderr)
    pts=[z.split() for z in lines[:-1]]
    assert len(pts)==len(row['points'])==row['lower']==row['upper']
    for u,v in pts:
        x,y=map(Q,(u,v));assert y*y==prod(x-r for r in E)
    return pts
def run(path,R,only):
    rows=json.loads((p/path).read_text());out=[]
    for row in rows:
      if len(row['points'])<4 or (only and row['t']!=only):continue
      pts=reduce_one(row);E=row['roots'];w=[*map(str,E),str(len(pts)),'0','0','3',*(v for pt in pts for v in pt),*(str(v) for r in E for v in (r,0,0))]
      result=subprocess.run([str(helpers/'pair_edges'),str(R),'/dev/stdout','all'],input=' '.join(w)+'\n',text=True,capture_output=True,check=True)
      counts=Counter();hits={}
      for ln in result.stdout.splitlines():
        rec=json.loads(ln)
        if rec[0]=='edge':
          _,roots,sign,v,w=rec
          for abc,xs in edge(sorted(sign*r for r in roots),Q(v),Q(w),counts):hits.setdefault(abc,set()).update(xs)
        elif len(rec)==4:counts['abscissas']=rec[1]
        else:counts.update(pairs=rec[1],gcd_tests=rec[-1],edges=rec[2])
      out.append(dict(t=row['t'],roots=E,points=pts,radius=R,saturation_prime_bound=1000,stats=counts,hits=[[a,sorted(v)] for a,v in hits.items()]))
      print(row['t'],counts,[(a,len(v)) for a,v in hits.items()],flush=True)
      if any(len(v)>=6 for v in hits.values()):print('SIX',out[-1],flush=True)
    name='all' if not only else only.replace('/','_')
    (p/f'jumped-{name}-r{R}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),sys.argv[3] if len(sys.argv)>3 else '')
