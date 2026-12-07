import json,csv,math,itertools
from fractions import Fraction as F
from pathlib import Path
def square(x):
 if x<0:return None
 a=math.isqrt(x.numerator);b=math.isqrt(x.denominator)
 return F(a,b) if a*a==x.numerator and b*b==x.denominator else None
def run():
 tuples=[tuple(sorted(F(z) for z in r['entries'].split())) for r in csv.DictReader(Path('rstation-P41-sextuples.csv').read_text().splitlines())]
 work=0;added=0;count=0
 with open('rstation-sextuple-curves.jsonl') as source,open('rstation-expanded-curves.jsonl','w') as out:
  for ln in source:
   r=json.loads(ln);known={F(x):F(y) for x,y in r['points']};p=F(r['p']);G=F(r['scale'])
   for t,idx in r['sources']:
    a,b,c=[tuples[t][i] for i in idx];es=sorted((-a*b,-a*c,-b*c));g=es[2]-es[0];d=square(g/G);assert d
    Q=(1-es[0])/g;Y=square((1+a*b)*(1+a*c)*(1+b*c))/(g*d)
    assert Y*Y==G*Q*(Q-p)*(Q-1);work+=1
    if Q not in known:added+=1;known[Q]=Y
   r['points']=[[str(x),str(y)] for x,y in sorted(known.items())]
   out.write(json.dumps(r,separators=(',',':'))+'\n');count+=1
 print({'curves':count,'source_triples':work,'additional_base_points':added},flush=True)
if __name__=='__main__':run()
