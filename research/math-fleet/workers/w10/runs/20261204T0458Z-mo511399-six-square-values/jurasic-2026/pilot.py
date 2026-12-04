"""Exact finite augmentation of the credited Jurasic 2026 family.

This is research towards MO511399, not a proof of that existential.
The original published counterexample is credited to Ana and Matej Jurasic.
"""
from pathlib import Path
from fractions import Fraction as F
from math import gcd,isqrt
import json,sys,time,hashlib
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'elliptic-search'))
from pell_ec import Curve,point
from seed_group import candidates

def source_case():
 a,b,c=5,115,19726599787079129775103071759543738099950374011720
 vals=[8569332541111894343538801554602513003703076192,
       34307130064485443087135776973119544521652824368,
       45410624140523615630392927651668130503572757271903488]
 for x in vals:
  v=(a*x+1)*(b*x+1)*(c*x+1);assert isqrt(v)**2==v
 g=gcd(gcd(a,b),c)
 return (a//g,b//g,c//g),[g*x for x in vals]

if __name__=='__main__':
 radius=int(sys.argv[1]) if len(sys.argv)>1 else 4
 abc,xs=source_case();started=time.monotonic()
 result=candidates(*abc,xs,radius)
 result['elapsed_seconds']=time.monotonic()-started
 result['credit']='Ana Jurasic and Matej Jurasic, 2026; original three-input construction, not this work.'
 result['source']='https://dujella.github.io/diophell-errata.html'
 result['paper']='https://arxiv.org/abs/2608.22635'
 result['scope']='Finite L1 combinations of the point at0 and the three cited positive inputs, plus all rational2-torsion translates. No rank or integral-point completeness assertion.'
 result['verification']={str(x):str(isqrt((abc[0]*x+1)*(abc[1]*x+1)*(abc[2]*x+1))) for x in result['all_positive']}
 out=Path(__file__).parent/('radius-'+str(radius)+'.json');out.write_text(json.dumps(result,indent=2)+'\n')
 print(json.dumps(result))
