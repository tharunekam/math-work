from fractions import Fraction as F
from math import prod,isqrt
from pathlib import Path
import json,sys,time
from cremona_generators import visit
from gcd_cliques import compute

def load(path):
 if path.suffix=='.json':
  return {tuple(r['triple']):r['all_positive_inputs'] for r in json.loads(path.read_text()) if r.get('all_positive_inputs')}
 cases={}
 for l in path.read_text().splitlines():
  a,b,c,k,*xs=map(int,l.split());assert len(xs)==k;cases[a,b,c]=xs
 return cases

def run(a,b,c,xs,radius,bc,minimum):
 mult=a*b*c;B=a*b+a*c+b*c;C=mult*(a+b+c);roots=[F(-a*b),F(-a*c),F(-b*c)]
 generators=[]
 for x in [0,*xs]:
  y2=prod(A*x+1 for A in (a,b,c));y=isqrt(y2);assert y*y==y2;generators.append((F(mult*x),F(mult*y)))
 pts=visit(generators,radius,B,C,[None],[None,*[(r,F(0)) for r in roots]],bc)
 rep=compute([],pts,roots=roots,minimum=minimum,affine_only=True)
 out={}
 for chart in rep['charts']:
  for sol in chart['found']:out.setdefault(tuple(sol['coeffs']),set()).update(sol['x'])
 return {'original':[a,b,c],'original_xs':xs,'size':len(pts),'qualifying_cliques':sum(ch['nodes'][-1] for ch in rep['charts']),'capped':sum(len(ch['unsearched_large']) for ch in rep['charts']),'models':[{'abc':coeff,'x':sorted(xx)} for coeff,xx in sorted(out.items())]}
if __name__=='__main__':
 radius,bc,minimum=map(int,sys.argv[1:4]);outpath=Path(sys.argv[4]);cases={}
 for n in sys.argv[5:]:
  for k,xx in load(Path(n)).items():cases.setdefault(k,set()).update(xx)
 with outpath.open('w') as stream:
  for c,xs in sorted(cases.items(),key=lambda item:-len(item[1])):
   ans=run(*c,sorted(xs),radius,bc,minimum);print(json.dumps(ans),file=stream,flush=True)
