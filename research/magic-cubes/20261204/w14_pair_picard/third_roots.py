"""Find three simple reduced zeros of every nontrivial bounded radicand."""
from pathlib import Path
import sys
from math import gcd
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'global_after6'))
import all_axis_branch as audit
from all_axis_branch import W,div
def pair(t,M,_f,_idx):
 f=(t**4+22*t*t-135)%M;d=4*f%M
 if gcd(d,M)!=1:raise ValueError
 def roots(t):
  x=4*(t*t-4*t+7)*(t*t+27)%M
  y=8*(t*t+27)*(t**4-6*t**3+30*t*t-98*t+81)%M
  return div(y-36*d,6*x,M),div(y+36*d,6*x,M)
 l,u=roots(t);lm,um=roots(-t)
 lv=div((t*t+11)*(f-2048)-36*d,6*(f+1024),M)
 D=(l**3-lm**3)%M
 if gcd(D,M)!=1:raise ValueError
 return D,(lv**3-lm**3)%M,W(l,lm,D,M),W(u,um,D,M)
if __name__=='__main__':
 audit.here=here;audit.CAPS=[[68]];audit.pair=pair;audit.run(0,0)
