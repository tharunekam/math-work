"""Primitive-coefficient extension of the preceding finite Pell-pair pilot.

The independent auditor observed g=gcd(a,b,2n), and the weaker exact condition
ab | g*((a+b)*(n^2-1)+sign*2*r*n). Existing six receipts are reused.
"""
from pathlib import Path
from math import gcd,isqrt
import time,json
from saturated_pilot import search

def params():
 for r in range(2,501):
  D=r*r-1
  for a in range(1,isqrt(D)+1):
   if D%a:continue
   b=D//a
   if a>=b:continue
   for sign in (1,-1):
    for n in range(2,65):
     g=gcd(gcd(a,b),2*n)
     if g*((a+b)*(n*n-1)+sign*2*r*n)%D==0:yield r,a,b,n,sign

def model(row):
 r,a,b,n,sign=row;U,V=1,0
 for _ in range(n):U,V=r*U+a*b*V,U+r*V
 c=(a+b)*V*V+sign*2*U*V;g=gcd(gcd(a,b),c)
 assert g==gcd(gcd(a,b),2*n) and c>a+b
 assert g*(c-a-b)%(a*b)==0
 assert isqrt(a*c+1)**2==a*c+1 and isqrt(b*c+1)**2==b*c+1
 s=isqrt((a*b+1)*(a*c+1)*(b*c+1));z=a+b+c+2*a*b*c
 known=sorted([g*(z-2*s),g*(c-a-b)//(a*b),g*(z+2*s)])
 aa,bb,cc=a//g,b//g,c//g
 for x in known:
  v=(aa*x+1)*(bb*x+1)*(cc*x+1);assert x>0 and isqrt(v)**2==v
 return c,known

if __name__=='__main__':
 base=Path(__file__).parent;outdir=base/'primitive-results';outdir.mkdir(exist_ok=True)
 original=json.loads((base/'pair-family-results.json').read_text())
 completed={tuple(r['parameters']):r for r in original['rows']}
 for p in outdir.glob('r*.json'):
  r=json.loads(p.read_text());completed[tuple(r['parameters'])]=r
 all_params=list(params());started=time.monotonic();rows=[];newly_run=0
 for row in all_params:
  if row in completed:rows.append(completed[row]);continue
  if time.monotonic()-started>120:break
  r,a,b,n,sign=row;c,known=model(row)
  result=search(a,b,c,12,primitive=True)
  result.update(parameters=list(row),known=known,new=sorted(set(map(int,result['positive']))-set(known)))
  (outdir/('r%d-a%d-b%d-n%d-s%d.json'%row)).write_text(json.dumps(result,indent=2)+'\n')
  completed[row]=result;rows.append(result);newly_run+=1
  print(json.dumps({'parameters':row,'primitive_pair':result['triple'][:2],'positive_count':len(result['positive']),'new_count':len(result['new']),'elapsed':round(time.monotonic()-started,2)}),flush=True)
 done={tuple(r['parameters']) for r in rows};missing=[r for r in all_params if r not in done]
 summary={'rmax':500,'nmin':2,'nmax':64,'selected_models':len(all_params),'covered_this_receipt':len(rows),'newly_run':newly_run,'completed':not missing,'missing_parameters':missing,'elapsed_seconds':time.monotonic()-started,'counts':{str(k):sum(len(r['positive'])==k for r in rows) for k in sorted(set(len(r['positive']) for r in rows))},'six_found':any(len(r['positive'])>=6 for r in rows),'source_credit':'Ana and Matej Jurasic, original construction. Primitive congruence extension independently derived in this research.'}
 (base/'primitive-summary.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps(summary))
