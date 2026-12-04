"""Construct all triples from the positive full basis on the shared rank-four gap."""
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations
from math import prod,lcm
import sys
from sympy import factorint,integer_nthroot
from high_incident_data import ranks,HERE,gp
sys.path.insert(0,str(HERE.parent/'root'))
import fixed_ratio_selmer as er

def cf(q):
 fs={int(p):int(e) for p,e in factorint(q.numerator).items()}
 for p,e in factorint(q.denominator).items():fs[int(p)]=fs.get(int(p),0)-int(e)
 d=prod(p**(e%3) for p,e in fs.items());c=prod(F(p)**(e//3) for p,e in fs.items())
 assert q==d*c**3
 return d,c,{p:e%3 for p,e in fs.items() if e%3}

def points(r):
 return sorted([((y-36*27937)/(6*x),(y+36*27937)/(6*x)) for x,y in r])

def seed(g):
 low=[row[0] for row in g]; hi=[row[1] for row in g]
 mid,small,big=1,0,2
 v=(low[big]**3-low[mid]**3)/(low[big]**3-low[small]**3);D=v*(1-v)
 d,c,fs=cf(D)
 def weighted(a,b):return ((-4*D*a*b)/(c*c),4*D*(2*v*a**3-1)/(c**3))
 controls=[weighted(F(1),F(1)),weighted(low[0]/low[1],low[2]/low[1]),weighted(hi[0]/hi[1],hi[2]/hi[1])]
 assert all(y*y==x**3+16*d*d for x,y in controls)
 er.factor_exact=lambda n:sorted(fs.items()) if n==d else sorted(factorint(n).items())
 upper=er.certificate(d)['rank_upper_bound']
 scale=lcm(*(t.denominator for pair in g for t in pair));rr=[[int(t*scale) for t in pair] for pair in g]
 return rr,v,D,d,c,upper,controls

def main():
 pp=points(ranks()[27937][2]);print('four positive free generators',pp)
 for i,j in combinations(range(4),2):
  d,c,fs=cf(pp[j][0]**3-pp[i][0]**3); print('pair',i,j,'gap',d,'known rank',ranks().get(d,(None,None))[:2])
 for idx,t in enumerate(combinations(pp,3)):
  rr,v,D,d,c,upper,pts=seed(t)
  print('triple',idx,'integer columns',rr,'weight',v,'weighted D class',d,'Selmer upper',upper,flush=True)
  script=f'E=ellinit([0,0,0,0,16*{d}^2]);P={gp(pts)};print("weighted model rank ",ellrank(E,0,P));print("Gram ",ellheightmatrix(E,P));quit;\n'
  (HERE/f'shared_weight_{idx}.gp').write_text(script)
if __name__=='__main__': main()
